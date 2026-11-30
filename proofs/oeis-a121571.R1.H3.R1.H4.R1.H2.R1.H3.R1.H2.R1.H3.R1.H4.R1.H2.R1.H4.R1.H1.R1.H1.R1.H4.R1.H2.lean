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
private theorem qBound : ∀ q ∈ queries, q ≤ 143873082+77010242 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 27152289 then (if q < 23622557 then (if q < 22338897 then (if q < 21655566 then (if q < 21390713 then (if q < 21278980 then (if q < 21176912 then (if q < 21108585 then (q == 21100137) else (if q < 21168845 then (q == 21108585) else (q == 21168845))) else (if q < 21208177 then (q == 21176912) else (if q < 21266249 then (q == 21208177) else (q == 21266249)))) else (if q < 21316654 then (if q < 21300029 then (q == 21278980) else (if q < 21312560 then (q == 21300029) else (q == 21312560))) else (if q < 21326509 then (q == 21316654) else (if q < 21328598 then (q == 21326509) else (q == 21328598))))) else (if q < 21503578 then (if q < 21451591 then (if q < 21413240 then (q == 21390713) else (if q < 21450914 then (q == 21413240) else (q == 21450914))) else (if q < 21468340 then (q == 21451591) else (if q < 21486829 then (q == 21468340) else (q == 21486829)))) else (if q < 21595306 then (if q < 21504968 then (q == 21503578) else (if q < 21521717 then (q == 21504968) else (q == 21521717))) else (if q < 21609255 then (q == 21595306) else (if q < 21626004 then (q == 21609255) else (q == 21626004)))))) else (if q < 21939784 then (if q < 21764694 then (if q < 21720898 then (if q < 21656654 then (q == 21655566) else (if q < 21695986 then (q == 21656654) else (q == 21695986))) else (if q < 21737647 then (q == 21720898) else (if q < 21746992 then (q == 21737647) else (q == 21746992)))) else (if q < 21895878 then (if q < 21781443 then (q == 21764694) else (if q < 21831634 then (q == 21781443) else (q == 21831634))) else (if q < 21922358 then (q == 21895878) else (if q < 21939107 then (q == 21922358) else (q == 21939107))))) else (if q < 22074044 then (if q < 22047564 then (if q < 21956138 then (q == 21939784) else (if q < 21999985 then (q == 21956138) else (q == 21999985))) else (if q < 22050176 then (q == 22047564) else (if q < 22064189 then (q == 22050176) else (q == 22064189)))) else (if q < 22221853 then (if q < 22124449 then (q == 22074044) else (if q < 22182521 then (q == 22124449) else (q == 22182521))) else (if q < 22278637 then (q == 22221853) else (if q < 22282113 then (q == 22278637) else (q == 22282113))))))) else (if q < 22952172 then (if q < 22706285 then (if q < 22487794 then (if q < 22380705 then (if q < 22356790 then (q == 22338897) else (if q < 22373539 then (q == 22356790) else (q == 22373539))) else (if q < 22393756 then (q == 22380705) else (if q < 22403101 then (q == 22393756) else (q == 22403101)))) else (if q < 22638392 then (if q < 22548054 then (q == 22487794) else (if q < 22621643 then (q == 22548054) else (q == 22621643))) else (if q < 22656094 then (q == 22638392) else (if q < 22703673 then (q == 22656094) else (q == 22703673))))) else (if q < 22838630 then (if q < 22797711 then (if q < 22723034 then (q == 22706285) else (if q < 22747520 then (q == 22723034) else (q == 22747520))) else (if q < 22807780 then (q == 22797711) else (if q < 22812150 then (q == 22807780) else (q == 22812150)))) else (if q < 22916257 then (if q < 22857971 then (q == 22838630) else (if q < 22899508 then (q == 22857971) else (q == 22899508))) else (if q < 22934746 then (q == 22916257) else (if q < 22951495 then (q == 22934746) else (q == 22951495)))))) else (if q < 23294501 then (if q < 23090526 then (if q < 23036814 then (if q < 22966448 then (q == 22952172) else (if q < 23029648 then (q == 22966448) else (q == 23029648))) else (if q < 23074488 then (q == 23036814) else (if q < 23086432 then (q == 23074488) else (q == 23086432)))) else (if q < 23226174 then (if q < 23143903 then (q == 23090526) else (if q < 23194909 then (q == 23143903) else (q == 23194909))) else (if q < 23234241 then (q == 23226174) else (if q < 23279551 then (q == 23234241) else (q == 23279551))))) else (if q < 23403629 then (if q < 23369178 then (if q < 23295589 then (q == 23294501) else (if q < 23333263 then (q == 23295589) else (q == 23333263))) else (if q < 23383838 then (q == 23369178) else (if q < 23385927 then (q == 23383838) else (q == 23385927)))) else (if q < 23495481 then (if q < 23453820 then (q == 23403629) else (if q < 23470569 then (q == 23453820) else (q == 23470569))) else (if q < 23562297 then (if q < 23512106 then (q == 23495481) else (q == 23512106)) else (if q < 23572366 then (q == 23562297) else (q == 23572366)))))))) else (if q < 25269940 then (if q < 24477565 then (if q < 23989372 then (if q < 23821456 then (if q < 23713983 then (if q < 23647043 then (q == 23622557) else (if q < 23663792 then (q == 23647043) else (q == 23663792))) else (if q < 23778227 then (q == 23713983) else (if q < 23804707 then (q == 23778227) else (q == 23804707)))) else (if q < 23851018 then (if q < 23822023 then (q == 23821456) else (if q < 23838487 then (q == 23822023) else (q == 23838487))) else (if q < 23882283 then (q == 23851018) else (if q < 23979687 then (q == 23882283) else (q == 23979687))))) else (if q < 24305888 then (if q < 24131373 then (if q < 24039947 then (q == 23989372) else (if q < 24042036 then (q == 24039947) else (q == 24042036))) else (if q < 24151590 then (q == 24131373) else (if q < 24245628 then (q == 24151590) else (q == 24245628)))) else (if q < 24396226 then (if q < 24319901 then (q == 24305888) else (if q < 24370092 then (q == 24319901) else (q == 24370092))) else (if q < 24434336 then (q == 24396226) else (if q < 24451085 then (q == 24434336) else (q == 24451085)))))) else (if q < 24895959 then (if q < 24713423 then (if q < 24588634 then (if q < 24538443 then (q == 24477565) else (if q < 24586022 then (q == 24538443) else (q == 24586022))) else (if q < 24605383 then (q == 24588634) else (if q < 24674091 then (q == 24605383) else (q == 24674091)))) else (if q < 24833844 then (if q < 24787482 then (q == 24713423) else (if q < 24817095 then (q == 24787482) else (q == 24817095))) else (if q < 24848360 then (q == 24833844) else (if q < 24865109 then (q == 24848360) else (q == 24865109))))) else (if q < 25052335 then (if q < 24919163 then (if q < 24901737 then (q == 24895959) else (if q < 24918486 then (q == 24901737) else (q == 24918486))) else (if q < 24956837 then (q == 24919163) else (if q < 24992075 then (q == 24956837) else (q == 24992075)))) else (if q < 25143761 then (if q < 25053423 then (q == 25052335) else (if q < 25091097 then (q == 25053423) else (q == 25091097))) else (if q < 25201232 then (if q < 25161900 then (q == 25143761) else (q == 25161900)) else (if q < 25261492 then (q == 25201232) else (q == 25261492))))))) else (if q < 26077735 then (if q < 25704372 then (if q < 25460958 then (if q < 25336169 then (if q < 25285978 then (q == 25269940) else (if q < 25330200 then (q == 25285978) else (q == 25330200))) else (if q < 25352918 then (q == 25336169) else (if q < 25421626 then (q == 25352918) else (q == 25421626)))) else (if q < 25579290 then (if q < 25489953 then (q == 25460958) else (if q < 25521218 then (q == 25489953) else (q == 25521218))) else (if q < 25612946 then (q == 25579290) else (if q < 25629695 then (q == 25612946) else (q == 25629695))))) else (if q < 25862036 then (if q < 25764632 then (if q < 25747206 then (q == 25704372) else (if q < 25763955 then (q == 25747206) else (q == 25763955))) else (if q < 25799870 then (q == 25764632) else (if q < 25818009 then (q == 25799870) else (q == 25818009)))) else (if q < 26009027 then (if q < 25908347 then (q == 25862036) else (if q < 25922296 then (q == 25908347) else (q == 25922296))) else (if q < 26033939 then (q == 26009027) else (if q < 26046701 then (q == 26033939) else (q == 26046701)))))) else (if q < 26669831 then (if q < 26363217 then (if q < 26296277 then (if q < 26208919 then (q == 26077735) else (if q < 26235399 then (q == 26208919) else (q == 26235399))) else (if q < 26313026 then (q == 26296277) else (if q < 26360481 then (q == 26313026) else (q == 26360481)))) else (if q < 26534894 then (if q < 26377230 then (q == 26363217) else (if q < 26518145 then (q == 26377230) else (q == 26518145))) else (if q < 26591678 then (q == 26534894) else (if q < 26595772 then (q == 26591678) else (q == 26595772))))) else (if q < 26934684 then (if q < 26800835 then (if q < 26730032 then (q == 26669831) else (if q < 26784086 then (q == 26730032) else (q == 26784086))) else (if q < 26874424 then (q == 26800835) else (if q < 26908875 then (q == 26874424) else (q == 26908875)))) else (if q < 27019326 then (if q < 26959066 then (q == 26934684) else (if q < 26969135 then (q == 26959066) else (q == 26969135))) else (if q < 27060561 then (if q < 27043812 then (q == 27019326) else (q == 27043812)) else (if q < 27110752 then (q == 27060561) else (q == 27110752))))))))) else (if q < 32312457 then (if q < 29447333 then (if q < 28117748 then (if q < 27629555 then (if q < 27387529 then (if q < 27251881 then (if q < 27212549 then (q == 27152289) else (if q < 27247787 then (q == 27212549) else (q == 27247787))) else (if q < 27343307 then (q == 27251881) else (if q < 27386141 then (q == 27343307) else (q == 27386141)))) else (if q < 27494618 then (if q < 27403567 then (q == 27387529) else (if q < 27456944 then (q == 27403567) else (q == 27456944))) else (if q < 27530533 then (q == 27494618) else (if q < 27547282 then (q == 27530533) else (q == 27547282))))) else (if q < 27808398 then (if q < 27716670 then (if q < 27646304 then (q == 27629555) else (if q < 27682219 then (q == 27646304) else (q == 27682219))) else (if q < 27766861 then (q == 27716670) else (if q < 27804535 then (q == 27766861) else (q == 27804535)))) else (if q < 27960084 then (if q < 27825147 then (q == 27808398) else (if q < 27875338 then (q == 27825147) else (q == 27875338))) else (if q < 27999416 then (q == 27960084) else (if q < 28091268 then (q == 27999416) else (q == 28091268)))))) else (if q < 29009715 then (if q < 28558669 then (if q < 28292728 then (if q < 28135064 then (q == 28117748) else (if q < 28242153 then (q == 28135064) else (q == 28242153))) else (if q < 28302413 then (q == 28292728) else (if q < 28353606 then (q == 28302413) else (q == 28353606)))) else (if q < 28841415 then (if q < 28747377 then (q == 28558669) else (if q < 28791224 then (q == 28747377) else (q == 28791224))) else (if q < 28851484 then (q == 28841415) else (if q < 28901675 then (q == 28851484) else (q == 28901675))))) else (if q < 29252452 then (if q < 29130136 then (if q < 29026464 then (q == 29009715) else (if q < 29101141 then (q == 29026464) else (q == 29101141))) else (if q < 29161401 then (q == 29130136) else (if q < 29214778 then (q == 29161401) else (q == 29214778)))) else (if q < 29305116 then (if q < 29268490 then (q == 29252452) else (if q < 29269878 then (q == 29268490) else (q == 29269878))) else (if q < 29404138 then (q == 29305116) else (if q < 29443470 then (q == 29404138) else (q == 29443470))))))) else (if q < 31026324 then (if q < 30017413 then (if q < 29686884 then (if q < 29582981 then (if q < 29497524 then (q == 29447333) else (if q < 29514273 then (q == 29497524) else (q == 29514273))) else (if q < 29599019 then (q == 29582981) else (if q < 29649210 then (q == 29599019) else (q == 29649210)))) else (if q < 29865727 then (if q < 29757250 then (q == 29686884) else (if q < 29773999 then (q == 29757250) else (q == 29773999))) else (if q < 29925987 then (q == 29865727) else (if q < 29999987 then (q == 29925987) else (q == 29999987))))) else (if q < 30609318 then (if q < 30342993 then (if q < 30060247 then (q == 30017413) else (if q < 30175077 then (q == 30060247) else (q == 30175077))) else (if q < 30359742 then (q == 30342993) else (if q < 30549058 then (q == 30359742) else (q == 30549058)))) else (if q < 30891387 then (if q < 30673522 then (q == 30609318) else (if q < 30831186 then (q == 30673522) else (q == 30831186))) else (if q < 30892064 then (q == 30891387) else (if q < 30908813 then (q == 30892064) else (q == 30908813)))))) else (if q < 31564922 then (if q < 31221916 then (if q < 31134801 then (if q < 31043073 then (q == 31026324) else (if q < 31097127 then (q == 31043073) else (q == 31097127))) else (if q < 31187465 then (q == 31134801) else (if q < 31205167 then (q == 31187465) else (q == 31205167)))) else (if q < 31356853 then (if q < 31272107 then (q == 31221916) else (if q < 31325819 then (q == 31272107) else (q == 31325819))) else (if q < 31465330 then (q == 31356853) else (if q < 31504662 then (q == 31465330) else (q == 31504662))))) else (if q < 31807659 then (if q < 31656348 then (if q < 31638922 then (q == 31564922) else (if q < 31639599 then (q == 31638922) else (q == 31639599))) else (if q < 31699182 then (q == 31656348) else (if q < 31790910 then (q == 31699182) else (q == 31790910)))) else (if q < 31942596 then (if q < 31843574 then (q == 31807659) else (if q < 31882336 then (q == 31843574) else (q == 31882336))) else (if q < 32117576 then (if q < 31981928 then (q == 31942596) else (q == 31981928)) else (if q < 32121439 then (q == 32117576) else (q == 32121439)))))))) else (if q < 36234709 then (if q < 34178768 then (if q < 33429845 then (if q < 33087516 then (if q < 32666647 then (if q < 32538445 then (q == 32312457) else (if q < 32555194 then (q == 32538445) else (q == 32555194))) else (if q < 32773736 then (q == 32666647) else (if q < 33083653 then (q == 32773736) else (q == 33083653)))) else (if q < 33262496 then (if q < 33104265 then (q == 33087516) else (if q < 33154456 then (q == 33104265) else (q == 33154456))) else (if q < 33322756 then (q == 33262496) else (if q < 33414182 then (q == 33322756) else (q == 33414182))))) else (if q < 33760374 then (if q < 33581531 then (if q < 33521271 then (q == 33429845) else (if q < 33565493 then (q == 33521271) else (q == 33565493))) else (if q < 33739762 then (q == 33581531) else (if q < 33756511 then (q == 33739762) else (q == 33756511)))) else (if q < 33999925 then (if q < 33810565 then (q == 33760374) else (if q < 33848239 then (q == 33810565) else (q == 33848239))) else (if q < 34070291 then (q == 33999925) else (if q < 34177380 then (q == 34070291) else (q == 34177380)))))) else (if q < 35447842 then (if q < 35144845 then (if q < 34595774 then (if q < 34313028 then (q == 34178768) else (if q < 34531570 then (q == 34313028) else (q == 34531570))) else (if q < 34656034 then (q == 34595774) else (if q < 34862099 then (q == 34656034) else (q == 34862099)))) else (if q < 35205105 then (if q < 35187679 then (q == 35144845) else (if q < 35204428 then (q == 35187679) else (q == 35204428))) else (if q < 35279105 then (q == 35205105) else (if q < 35339365 then (q == 35279105) else (q == 35339365))))) else (if q < 35817703 then (if q < 35622111 then (if q < 35487174 then (q == 35447842) else (if q < 35518208 then (q == 35487174) else (q == 35518208))) else (if q < 35638860 then (q == 35622111) else (if q < 35800954 then (q == 35638860) else (q == 35800954)))) else (if q < 35952640 then (if q < 35935214 then (q == 35817703) else (if q < 35951963 then (q == 35935214) else (q == 35951963))) else (if q < 36103951 then (if q < 36043691 then (q == 35952640) else (q == 36043691)) else (if q < 36195377 then (q == 36103951) else (q == 36195377))))))) else (if q < 39783466 then (if q < 37834312 then (if q < 37396694 then (if q < 37070028 then (if q < 36294969 then (q == 36234709) else (if q < 36851486 then (q == 36294969) else (q == 36851486))) else (if q < 37086777 then (q == 37070028) else (if q < 37245008 then (q == 37086777) else (q == 37245008)))) else (if q < 37682626 then (if q < 37400557 then (q == 37396694) else (if q < 37575537 then (q == 37400557) else (q == 37575537))) else (if q < 37742886 then (q == 37682626) else (if q < 37817563 then (q == 37742886) else (q == 37817563))))) else (if q < 38908815 then (if q < 38161280 then (if q < 37992543 then (q == 37834312) else (if q < 38052803 then (q == 37992543) else (q == 38052803))) else (if q < 38490421 then (q == 38161280) else (if q < 38844611 then (q == 38490421) else (q == 38844611)))) else (if q < 39457886 then (if q < 39127357 then (q == 38908815) else (if q < 39440460 then (q == 39127357) else (q == 39440460))) else (if q < 39500720 then (q == 39457886) else (if q < 39592146 then (q == 39500720) else (q == 39592146)))))) else (if q < 41978918 then (if q < 40356732 then (if q < 39935152 then (if q < 39800215 then (q == 39783466) else (if q < 39874892 then (q == 39800215) else (q == 39874892))) else (if q < 40113995 then (q == 39935152) else (if q < 40248255 then (q == 40113995) else (q == 40248255)))) else (if q < 41322809 then (if q < 40531001 then (q == 40356732) else (if q < 40547750 then (q == 40531001) else (q == 40547750))) else (if q < 41383069 then (q == 41322809) else (if q < 41558049 then (q == 41383069) else (q == 41558049))))) else (if q < 44036247 then (if q < 42305584 then (if q < 41995667 then (q == 41978918) else (if q < 42130604 then (q == 41995667) else (q == 42130604))) else (if q < 43440398 then (q == 42305584) else (if q < 43753501 then (q == 43440398) else (q == 43753501)))) else (if q < 44844042 then (if q < 44096507 then (q == 44036247) else (if q < 44187933 then (q == 44096507) else (q == 44187933))) else (if q < 46291959 then (if q < 45635850 then (q == 44844042) else (q == 45635850)) else (if q < 48349288 then (q == 46291959) else (q == 48349288))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 143873082 21098794 hit5) (upCost.drop 0) 5 55911448 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 29) 3 48349288 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 29) 2 34377407 13971881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 28) 3 48349288 0 = false := by
  change scan (hit5) (13971881 :: downCost.drop 29) 3 48349288 0 = false
  exact scan_reassemble (hit5) 13971881 (downCost.drop 29) 3 48349288 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 28) 2 34399326 13949962 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 27) 3 48349288 0 = false := by
  change scan (hit5) (13949962 :: downCost.drop 28) 3 48349288 0 = false
  exact scan_reassemble (hit5) 13949962 (downCost.drop 28) 3 48349288 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 27) 2 34411770 13937518 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 26) 3 48349288 0 = false := by
  change scan (hit5) (13937518 :: downCost.drop 27) 3 48349288 0 = false
  exact scan_reassemble (hit5) 13937518 (downCost.drop 27) 3 48349288 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 26) 2 34455736 13893552 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 25) 3 48349288 0 = false := by
  change scan (hit5) (13893552 :: downCost.drop 26) 3 48349288 0 = false
  exact scan_reassemble (hit5) 13893552 (downCost.drop 26) 3 48349288 0
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 25) 2 34491187 13858101 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 24) 3 48349288 0 = false := by
  change scan (hit5) (13858101 :: downCost.drop 25) 3 48349288 0 = false
  exact scan_reassemble (hit5) 13858101 (downCost.drop 25) 3 48349288 0
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 24) 2 34554870 13794418 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 23) 3 48349288 0 = false := by
  change scan (hit5) (13794418 :: downCost.drop 24) 3 48349288 0 = false
  exact scan_reassemble (hit5) 13794418 (downCost.drop 24) 3 48349288 0
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 23) 2 34662316 13686972 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 22) 3 48349288 0 = false := by
  change scan (hit5) (13686972 :: downCost.drop 23) 3 48349288 0 = false
  exact scan_reassemble (hit5) 13686972 (downCost.drop 23) 3 48349288 0
    (by decide) (by decide) down5Chunk12 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 22) 2 34727029 13622259 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 21) 3 48349288 0 = false := by
  change scan (hit5) (13622259 :: downCost.drop 22) 3 48349288 0 = false
  exact scan_reassemble (hit5) 13622259 (downCost.drop 22) 3 48349288 0
    (by decide) (by decide) down5Chunk14 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 21) 2 34762406 13586882 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 20) 3 48349288 0 = false := by
  change scan (hit5) (13586882 :: downCost.drop 21) 3 48349288 0 = false
  exact scan_reassemble (hit5) 13586882 (downCost.drop 21) 3 48349288 0
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 20) 2 34839609 13509679 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 19) 3 48349288 0 = false := by
  change scan (hit5) (13509679 :: downCost.drop 20) 3 48349288 0 = false
  exact scan_reassemble (hit5) 13509679 (downCost.drop 20) 3 48349288 0
    (by decide) (by decide) down5Chunk18 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 19) 2 34881603 13467685 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 18) 3 48349288 0 = false := by
  change scan (hit5) (13467685 :: downCost.drop 19) 3 48349288 0 = false
  exact scan_reassemble (hit5) 13467685 (downCost.drop 19) 3 48349288 0
    (by decide) (by decide) down5Chunk20 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 18) 2 34972808 13376480 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 17) 3 48349288 0 = false := by
  change scan (hit5) (13376480 :: downCost.drop 18) 3 48349288 0 = false
  exact scan_reassemble (hit5) 13376480 (downCost.drop 18) 3 48349288 0
    (by decide) (by decide) down5Chunk22 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 17) 2 35377380 12971908 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 16) 3 48349288 0 = false := by
  change scan (hit5) (12971908 :: downCost.drop 17) 3 48349288 0 = false
  exact scan_reassemble (hit5) 12971908 (downCost.drop 17) 3 48349288 0
    (by decide) (by decide) down5Chunk24 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 16) 2 35520527 12828761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 15) 3 48349288 0 = false := by
  change scan (hit5) (12828761 :: downCost.drop 16) 3 48349288 0 = false
  exact scan_reassemble (hit5) 12828761 (downCost.drop 16) 3 48349288 0
    (by decide) (by decide) down5Chunk26 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 15) 2 35761258 12588030 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 14) 3 48349288 0 = false := by
  change scan (hit5) (12588030 :: downCost.drop 15) 3 48349288 0 = false
  exact scan_reassemble (hit5) 12588030 (downCost.drop 15) 3 48349288 0
    (by decide) (by decide) down5Chunk28 down5Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 14) 2 35848865 12500423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan (hit5) (downCost.drop 13) 3 48349288 0 = false := by
  change scan (hit5) (12500423 :: downCost.drop 14) 3 48349288 0 = false
  exact scan_reassemble (hit5) 12500423 (downCost.drop 14) 3 48349288 0
    (by decide) (by decide) down5Chunk30 down5Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan (hit5) (downCost.drop 13) 2 36347129 12002159 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan (hit5) (downCost.drop 12) 3 48349288 0 = false := by
  change scan (hit5) (12002159 :: downCost.drop 13) 3 48349288 0 = false
  exact scan_reassemble (hit5) 12002159 (downCost.drop 13) 3 48349288 0
    (by decide) (by decide) down5Chunk32 down5Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan (hit5) (downCost.drop 12) 2 36459634 11889654 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan (hit5) (downCost.drop 11) 3 48349288 0 = false := by
  change scan (hit5) (11889654 :: downCost.drop 12) 3 48349288 0 = false
  exact scan_reassemble (hit5) 11889654 (downCost.drop 12) 3 48349288 0
    (by decide) (by decide) down5Chunk34 down5Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan (hit5) (downCost.drop 11) 2 36824999 11524289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan (hit5) (downCost.drop 10) 3 48349288 0 = false := by
  change scan (hit5) (11524289 :: downCost.drop 11) 3 48349288 0 = false
  exact scan_reassemble (hit5) 11524289 (downCost.drop 11) 3 48349288 0
    (by decide) (by decide) down5Chunk36 down5Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan (hit5) (downCost.drop 10) 2 37234743 11114545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan (hit5) (downCost.drop 9) 3 48349288 0 = false := by
  change scan (hit5) (11114545 :: downCost.drop 10) 3 48349288 0 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 10) 3 48349288 0
    (by decide) (by decide) down5Chunk38 down5Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan (hit5) (downCost.drop 10) 2 37534262 10815026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan (hit5) (downCost.drop 10) 1 26419717 21929571 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan (hit5) (downCost.drop 9) 2 37534262 10815026 = false := by
  change scan (hit5) (11114545 :: downCost.drop 10) 2 37534262 10815026 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 10) 2 37534262 10815026
    (by decide) (by decide) down5Chunk41 down5Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan (hit5) (downCost.drop 8) 3 48349288 0 = false := by
  change scan (hit5) (10815026 :: downCost.drop 9) 3 48349288 0 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 9) 3 48349288 0
    (by decide) (by decide) down5Chunk40 down5Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan (hit5) (downCost.drop 10) 2 38025715 10323573 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan (hit5) (downCost.drop 10) 1 26911170 21438118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan (hit5) (downCost.drop 9) 2 38025715 10323573 = false := by
  change scan (hit5) (11114545 :: downCost.drop 10) 2 38025715 10323573 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 10) 2 38025715 10323573
    (by decide) (by decide) down5Chunk45 down5Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan (hit5) (downCost.drop 9) 1 27210689 21138599 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan (hit5) (downCost.drop 8) 2 38025715 10323573 = false := by
  change scan (hit5) (10815026 :: downCost.drop 9) 2 38025715 10323573 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 9) 2 38025715 10323573
    (by decide) (by decide) down5Chunk47 down5Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan (hit5) (downCost.drop 7) 3 48349288 0 = false := by
  change scan (hit5) (10323573 :: downCost.drop 8) 3 48349288 0 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 8) 3 48349288 0
    (by decide) (by decide) down5Chunk44 down5Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan (hit5) (downCost.drop 10) 2 38571051 9778237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan (hit5) (downCost.drop 10) 1 27456506 20892782 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan (hit5) (downCost.drop 9) 2 38571051 9778237 = false := by
  change scan (hit5) (11114545 :: downCost.drop 10) 2 38571051 9778237 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 10) 2 38571051 9778237
    (by decide) (by decide) down5Chunk51 down5Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan (hit5) (downCost.drop 9) 1 27756025 20593263 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan (hit5) (downCost.drop 8) 2 38571051 9778237 = false := by
  change scan (hit5) (10815026 :: downCost.drop 9) 2 38571051 9778237 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 9) 2 38571051 9778237
    (by decide) (by decide) down5Chunk53 down5Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan (hit5) (downCost.drop 8) 1 28247478 20101810 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan (hit5) (downCost.drop 7) 2 38571051 9778237 = false := by
  change scan (hit5) (10323573 :: downCost.drop 8) 2 38571051 9778237 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 8) 2 38571051 9778237
    (by decide) (by decide) down5Chunk55 down5Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan (hit5) (downCost.drop 6) 3 48349288 0 = false := by
  change scan (hit5) (9778237 :: downCost.drop 7) 3 48349288 0 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 7) 3 48349288 0
    (by decide) (by decide) down5Chunk50 down5Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan (hit5) (downCost.drop 10) 2 38765457 9583831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan (hit5) (downCost.drop 10) 1 27650912 20698376 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan (hit5) (downCost.drop 9) 2 38765457 9583831 = false := by
  change scan (hit5) (11114545 :: downCost.drop 10) 2 38765457 9583831 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 10) 2 38765457 9583831
    (by decide) (by decide) down5Chunk59 down5Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan (hit5) (downCost.drop 9) 1 27950431 20398857 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan (hit5) (downCost.drop 8) 2 38765457 9583831 = false := by
  change scan (hit5) (10815026 :: downCost.drop 9) 2 38765457 9583831 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 9) 2 38765457 9583831
    (by decide) (by decide) down5Chunk61 down5Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan (hit5) (downCost.drop 8) 1 28441884 19907404 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan (hit5) (downCost.drop 7) 2 38765457 9583831 = false := by
  change scan (hit5) (10323573 :: downCost.drop 8) 2 38765457 9583831 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 8) 2 38765457 9583831
    (by decide) (by decide) down5Chunk63 down5Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan (hit5) (downCost.drop 7) 1 28987220 19362068 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan (hit5) (downCost.drop 6) 2 38765457 9583831 = false := by
  change scan (hit5) (9778237 :: downCost.drop 7) 2 38765457 9583831 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 7) 2 38765457 9583831
    (by decide) (by decide) down5Chunk65 down5Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan (hit5) (downCost.drop 5) 3 48349288 0 = false := by
  change scan (hit5) (9583831 :: downCost.drop 6) 3 48349288 0 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 6) 3 48349288 0
    (by decide) (by decide) down5Chunk58 down5Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan (hit5) (downCost.drop 10) 2 39838708 8510580 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan (hit5) (downCost.drop 10) 1 28724163 19625125 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan (hit5) (downCost.drop 9) 2 39838708 8510580 = false := by
  change scan (hit5) (11114545 :: downCost.drop 10) 2 39838708 8510580 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 10) 2 39838708 8510580
    (by decide) (by decide) down5Chunk69 down5Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan (hit5) (downCost.drop 9) 1 29023682 19325606 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan (hit5) (downCost.drop 8) 2 39838708 8510580 = false := by
  change scan (hit5) (10815026 :: downCost.drop 9) 2 39838708 8510580 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 9) 2 39838708 8510580
    (by decide) (by decide) down5Chunk71 down5Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan (hit5) (downCost.drop 8) 1 29515135 18834153 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan (hit5) (downCost.drop 7) 2 39838708 8510580 = false := by
  change scan (hit5) (10323573 :: downCost.drop 8) 2 39838708 8510580 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 8) 2 39838708 8510580
    (by decide) (by decide) down5Chunk73 down5Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan (hit5) (downCost.drop 7) 1 30060471 18288817 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan (hit5) (downCost.drop 6) 2 39838708 8510580 = false := by
  change scan (hit5) (9778237 :: downCost.drop 7) 2 39838708 8510580 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 7) 2 39838708 8510580
    (by decide) (by decide) down5Chunk75 down5Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan (hit5) (downCost.drop 6) 1 30254877 18094411 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan (hit5) (downCost.drop 5) 2 39838708 8510580 = false := by
  change scan (hit5) (9583831 :: downCost.drop 6) 2 39838708 8510580 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 6) 2 39838708 8510580
    (by decide) (by decide) down5Chunk77 down5Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan (hit5) (downCost.drop 4) 3 48349288 0 = false := by
  change scan (hit5) (8510580 :: downCost.drop 5) 3 48349288 0 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 5) 3 48349288 0
    (by decide) (by decide) down5Chunk68 down5Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan (hit5) (downCost.drop 10) 2 40074644 8274644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk82 : scan (hit5) (downCost.drop 10) 1 28960099 19389189 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk83 : scan (hit5) (downCost.drop 9) 2 40074644 8274644 = false := by
  change scan (hit5) (11114545 :: downCost.drop 10) 2 40074644 8274644 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 10) 2 40074644 8274644
    (by decide) (by decide) down5Chunk81 down5Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk84 : scan (hit5) (downCost.drop 9) 1 29259618 19089670 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk85 : scan (hit5) (downCost.drop 8) 2 40074644 8274644 = false := by
  change scan (hit5) (10815026 :: downCost.drop 9) 2 40074644 8274644 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 9) 2 40074644 8274644
    (by decide) (by decide) down5Chunk83 down5Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk86 : scan (hit5) (downCost.drop 8) 1 29751071 18598217 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk87 : scan (hit5) (downCost.drop 7) 2 40074644 8274644 = false := by
  change scan (hit5) (10323573 :: downCost.drop 8) 2 40074644 8274644 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 8) 2 40074644 8274644
    (by decide) (by decide) down5Chunk85 down5Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk88 : scan (hit5) (downCost.drop 7) 1 30296407 18052881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk89 : scan (hit5) (downCost.drop 6) 2 40074644 8274644 = false := by
  change scan (hit5) (9778237 :: downCost.drop 7) 2 40074644 8274644 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 7) 2 40074644 8274644
    (by decide) (by decide) down5Chunk87 down5Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk90 : scan (hit5) (downCost.drop 6) 1 30490813 17858475 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk91 : scan (hit5) (downCost.drop 5) 2 40074644 8274644 = false := by
  change scan (hit5) (9583831 :: downCost.drop 6) 2 40074644 8274644 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 6) 2 40074644 8274644
    (by decide) (by decide) down5Chunk89 down5Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk92 : scan (hit5) (downCost.drop 5) 1 31564064 16785224 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk93 : scan (hit5) (downCost.drop 4) 2 40074644 8274644 = false := by
  change scan (hit5) (8510580 :: downCost.drop 5) 2 40074644 8274644 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 5) 2 40074644 8274644
    (by decide) (by decide) down5Chunk91 down5Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk94 : scan (hit5) (downCost.drop 3) 3 48349288 0 = false := by
  change scan (hit5) (8274644 :: downCost.drop 4) 3 48349288 0 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 4) 3 48349288 0
    (by decide) (by decide) down5Chunk80 down5Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk95 : scan (hit5) (downCost.drop 10) 2 40569021 7780267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk96 : scan (hit5) (downCost.drop 10) 1 29454476 18894812 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk97 : scan (hit5) (downCost.drop 9) 2 40569021 7780267 = false := by
  change scan (hit5) (11114545 :: downCost.drop 10) 2 40569021 7780267 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 10) 2 40569021 7780267
    (by decide) (by decide) down5Chunk95 down5Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk98 : scan (hit5) (downCost.drop 9) 1 29753995 18595293 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk99 : scan (hit5) (downCost.drop 8) 2 40569021 7780267 = false := by
  change scan (hit5) (10815026 :: downCost.drop 9) 2 40569021 7780267 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 9) 2 40569021 7780267
    (by decide) (by decide) down5Chunk97 down5Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk100 : scan (hit5) (downCost.drop 8) 1 30245448 18103840 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk101 : scan (hit5) (downCost.drop 7) 2 40569021 7780267 = false := by
  change scan (hit5) (10323573 :: downCost.drop 8) 2 40569021 7780267 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 8) 2 40569021 7780267
    (by decide) (by decide) down5Chunk99 down5Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk102 : scan (hit5) (downCost.drop 7) 1 30790784 17558504 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk103 : scan (hit5) (downCost.drop 6) 2 40569021 7780267 = false := by
  change scan (hit5) (9778237 :: downCost.drop 7) 2 40569021 7780267 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 7) 2 40569021 7780267
    (by decide) (by decide) down5Chunk101 down5Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk104 : scan (hit5) (downCost.drop 6) 1 30985190 17364098 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk105 : scan (hit5) (downCost.drop 5) 2 40569021 7780267 = false := by
  change scan (hit5) (9583831 :: downCost.drop 6) 2 40569021 7780267 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 6) 2 40569021 7780267
    (by decide) (by decide) down5Chunk103 down5Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk106 : scan (hit5) (downCost.drop 5) 1 32058441 16290847 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk107 : scan (hit5) (downCost.drop 4) 2 40569021 7780267 = false := by
  change scan (hit5) (8510580 :: downCost.drop 5) 2 40569021 7780267 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 5) 2 40569021 7780267
    (by decide) (by decide) down5Chunk105 down5Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk108 : scan (hit5) (downCost.drop 4) 1 32294377 16054911 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk109 : scan (hit5) (downCost.drop 3) 2 40569021 7780267 = false := by
  change scan (hit5) (8274644 :: downCost.drop 4) 2 40569021 7780267 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 4) 2 40569021 7780267
    (by decide) (by decide) down5Chunk107 down5Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk110 : scan (hit5) (downCost.drop 2) 3 48349288 0 = false := by
  change scan (hit5) (7780267 :: downCost.drop 3) 3 48349288 0 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 3) 3 48349288 0
    (by decide) (by decide) down5Chunk94 down5Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk111 : scan (hit5) (downCost.drop 10) 2 40827774 7521514 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk112 : scan (hit5) (downCost.drop 10) 1 29713229 18636059 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk113 : scan (hit5) (downCost.drop 9) 2 40827774 7521514 = false := by
  change scan (hit5) (11114545 :: downCost.drop 10) 2 40827774 7521514 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 10) 2 40827774 7521514
    (by decide) (by decide) down5Chunk111 down5Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk114 : scan (hit5) (downCost.drop 9) 1 30012748 18336540 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk115 : scan (hit5) (downCost.drop 8) 2 40827774 7521514 = false := by
  change scan (hit5) (10815026 :: downCost.drop 9) 2 40827774 7521514 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 9) 2 40827774 7521514
    (by decide) (by decide) down5Chunk113 down5Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk116 : scan (hit5) (downCost.drop 8) 1 30504201 17845087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk117 : scan (hit5) (downCost.drop 7) 2 40827774 7521514 = false := by
  change scan (hit5) (10323573 :: downCost.drop 8) 2 40827774 7521514 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 8) 2 40827774 7521514
    (by decide) (by decide) down5Chunk115 down5Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk118 : scan (hit5) (downCost.drop 7) 1 31049537 17299751 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk119 : scan (hit5) (downCost.drop 6) 2 40827774 7521514 = false := by
  change scan (hit5) (9778237 :: downCost.drop 7) 2 40827774 7521514 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 7) 2 40827774 7521514
    (by decide) (by decide) down5Chunk117 down5Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk120 : scan (hit5) (downCost.drop 6) 1 31243943 17105345 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk121 : scan (hit5) (downCost.drop 5) 2 40827774 7521514 = false := by
  change scan (hit5) (9583831 :: downCost.drop 6) 2 40827774 7521514 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 6) 2 40827774 7521514
    (by decide) (by decide) down5Chunk119 down5Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk122 : scan (hit5) (downCost.drop 5) 1 32317194 16032094 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk123 : scan (hit5) (downCost.drop 4) 2 40827774 7521514 = false := by
  change scan (hit5) (8510580 :: downCost.drop 5) 2 40827774 7521514 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 5) 2 40827774 7521514
    (by decide) (by decide) down5Chunk121 down5Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk124 : scan (hit5) (downCost.drop 4) 1 32553130 15796158 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk125 : scan (hit5) (downCost.drop 3) 2 40827774 7521514 = false := by
  change scan (hit5) (8274644 :: downCost.drop 4) 2 40827774 7521514 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 4) 2 40827774 7521514
    (by decide) (by decide) down5Chunk123 down5Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk126 : scan (hit5) (downCost.drop 3) 1 33047507 15301781 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk127 : scan (hit5) (downCost.drop 2) 2 40827774 7521514 = false := by
  change scan (hit5) (7780267 :: downCost.drop 3) 2 40827774 7521514 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 3) 2 40827774 7521514
    (by decide) (by decide) down5Chunk125 down5Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk128 : scan (hit5) (downCost.drop 1) 3 48349288 0 = false := by
  change scan (hit5) (7521514 :: downCost.drop 2) 3 48349288 0 = false
  exact scan_reassemble (hit5) 7521514 (downCost.drop 2) 3 48349288 0
    (by decide) (by decide) down5Chunk110 down5Chunk127

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk129 : scan (hit5) (downCost.drop 10) 2 42552275 5797013 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk130 : scan (hit5) (downCost.drop 10) 1 31437730 16911558 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk131 : scan (hit5) (downCost.drop 9) 2 42552275 5797013 = false := by
  change scan (hit5) (11114545 :: downCost.drop 10) 2 42552275 5797013 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 10) 2 42552275 5797013
    (by decide) (by decide) down5Chunk129 down5Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk132 : scan (hit5) (downCost.drop 9) 1 31737249 16612039 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk133 : scan (hit5) (downCost.drop 8) 2 42552275 5797013 = false := by
  change scan (hit5) (10815026 :: downCost.drop 9) 2 42552275 5797013 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 9) 2 42552275 5797013
    (by decide) (by decide) down5Chunk131 down5Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk134 : scan (hit5) (downCost.drop 8) 1 32228702 16120586 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk135 : scan (hit5) (downCost.drop 7) 2 42552275 5797013 = false := by
  change scan (hit5) (10323573 :: downCost.drop 8) 2 42552275 5797013 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 8) 2 42552275 5797013
    (by decide) (by decide) down5Chunk133 down5Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk136 : scan (hit5) (downCost.drop 7) 1 32774038 15575250 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk137 : scan (hit5) (downCost.drop 6) 2 42552275 5797013 = false := by
  change scan (hit5) (9778237 :: downCost.drop 7) 2 42552275 5797013 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 7) 2 42552275 5797013
    (by decide) (by decide) down5Chunk135 down5Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk138 : scan (hit5) (downCost.drop 6) 1 32968444 15380844 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk139 : scan (hit5) (downCost.drop 5) 2 42552275 5797013 = false := by
  change scan (hit5) (9583831 :: downCost.drop 6) 2 42552275 5797013 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 6) 2 42552275 5797013
    (by decide) (by decide) down5Chunk137 down5Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk140 : scan (hit5) (downCost.drop 5) 1 34041695 14307593 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk141 : scan (hit5) (downCost.drop 4) 2 42552275 5797013 = false := by
  change scan (hit5) (8510580 :: downCost.drop 5) 2 42552275 5797013 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 5) 2 42552275 5797013
    (by decide) (by decide) down5Chunk139 down5Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk142 : scan (hit5) (downCost.drop 4) 1 34277631 14071657 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk143 : scan (hit5) (downCost.drop 3) 2 42552275 5797013 = false := by
  change scan (hit5) (8274644 :: downCost.drop 4) 2 42552275 5797013 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 4) 2 42552275 5797013
    (by decide) (by decide) down5Chunk141 down5Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk144 : scan (hit5) (downCost.drop 3) 1 34772008 13577280 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk145 : scan (hit5) (downCost.drop 2) 2 42552275 5797013 = false := by
  change scan (hit5) (7780267 :: downCost.drop 3) 2 42552275 5797013 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 3) 2 42552275 5797013
    (by decide) (by decide) down5Chunk143 down5Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk146 : scan (hit5) (downCost.drop 2) 1 35030761 13318527 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk147 : scan (hit5) (downCost.drop 1) 2 42552275 5797013 = false := by
  change scan (hit5) (7521514 :: downCost.drop 2) 2 42552275 5797013 = false
  exact scan_reassemble (hit5) 7521514 (downCost.drop 2) 2 42552275 5797013
    (by decide) (by decide) down5Chunk145 down5Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 3 48349288 0 = false := by
  change scan (hit5) (5797013 :: downCost.drop 1) 3 48349288 0 = false
  exact scan_reassemble (hit5) 5797013 (downCost.drop 1) 3 48349288 0
    (by decide) (by decide) down5Chunk128 down5Chunk147

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 143873082 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 143873082 77010242 3 5 21098794 28660954 downCost upCost queries hit5 downOrder upOrder qBound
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1.H2 := SparseExchangePoints.answer
