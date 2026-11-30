import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def upCost : List ℕ := [2482181,4121116,5878950,7761299,8417408,10474737,11922654,12670189,16652701,22956131,24923122,25935510,28019319,35959209,39685480,46353853,47758671,50641668,55153790,61532184,66597817,71913893]
private def queries : List ℕ := [203558415,203755684,204189487,204214524,204726258,204770821,205531130,206271853,206357657,206365193,208123027,208281705,208467305,208477302,209077266,209337036,210005376,210661485,211546880,212989424,214166731,214914266]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem downOrder : downCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem upOrder : upCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem qBound : ∀ q ∈ queries, q ≤ 140582102+74332164 := by decide +kernel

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
private def hit5Block0 (q : ℕ) : Bool := (if q < 29719572 then (if q < 29499809 then (if q < 29443361 then (if q < 29402378 then (if q < 29375379 then (q == 29375294) else (if q < 29397005 then (q == 29375379) else (q == 29397005))) else (if q < 29406469 then (q == 29402378) else (if q < 29439498 then (q == 29406469) else (q == 29439498)))) else (if q < 29484061 then (if q < 29467371 then (q == 29443361) else (if q < 29472744 then (q == 29467371) else (q == 29472744))) else (if q < 29487578 then (q == 29484061) else (if q < 29496835 then (q == 29487578) else (q == 29496835))))) else (if q < 29598176 then (if q < 29575848 then (if q < 29533972 then (q == 29499809) else (if q < 29537725 then (q == 29533972) else (q == 29537725))) else (if q < 29579004 then (q == 29575848) else (if q < 29593396 then (q == 29579004) else (q == 29593396)))) else (if q < 29646202 then (if q < 29603738 then (q == 29598176) else (if q < 29634379 then (q == 29603738) else (q == 29634379))) else (if q < 29678652 then (q == 29646202) else (if q < 29710108 then (q == 29678652) else (q == 29710108)))))) else (if q < 29906499 then (if q < 29797495 then (if q < 29772239 then (if q < 29728843 then (q == 29719572) else (if q < 29729569 then (q == 29728843) else (q == 29729569))) else (if q < 29783776 then (q == 29772239) else (if q < 29793773 then (q == 29783776) else (q == 29793773)))) else (if q < 29877116 then (if q < 29809726 then (q == 29797495) else (if q < 29813589 then (q == 29809726) else (q == 29813589))) else (if q < 29897143 then (q == 29877116) else (if q < 29905972 then (q == 29897143) else (q == 29905972))))) else (if q < 29988569 then (if q < 29920627 then (if q < 29907176 then (q == 29906499) else (if q < 29916841 then (q == 29907176) else (q == 29916841))) else (if q < 29934453 then (q == 29920627) else (if q < 29975343 then (q == 29934453) else (q == 29975343)))) else (if q < 30053114 then (if q < 30031403 then (q == 29988569) else (if q < 30037541 then (q == 30031403) else (q == 30037541))) else (if q < 30058487 then (q == 30053114) else (if q < 30062578 then (q == 30058487) else (q == 30062578)))))))
private def hit5Block1 (q : ℕ) : Bool := (if q < 30351273 then (if q < 30247344 then (if q < 30154004 then (if q < 30147247 then (if q < 30122829 then (q == 30069390) else (if q < 30139880 then (q == 30122829) else (q == 30139880))) else (if q < 30148382 then (q == 30147247) else (if q < 30149913 then (q == 30148382) else (q == 30149913)))) else (if q < 30235113 then (if q < 30155918 then (q == 30154004) else (if q < 30190081 then (q == 30155918) else (q == 30190081))) else (if q < 30237558 then (q == 30235113) else (if q < 30244370 then (q == 30237558) else (q == 30244370))))) else (if q < 30329533 then (if q < 30259847 then (if q < 30249505 then (q == 30247344) else (if q < 30259179 then (q == 30249505) else (q == 30259179))) else (if q < 30281507 then (q == 30259847) else (if q < 30323362 then (q == 30281507) else (q == 30323362)))) else (if q < 30334761 then (if q < 30330898 then (q == 30329533) else (if q < 30332847 then (q == 30330898) else (q == 30332847))) else (if q < 30342844 then (q == 30334761) else (if q < 30350644 then (q == 30342844) else (q == 30350644)))))) else (if q < 30574312 then (if q < 30465835 then (if q < 30385678 then (if q < 30375681 then (q == 30351273) else (if q < 30384952 then (q == 30375681) else (q == 30384952))) else (if q < 30393737 then (q == 30385678) else (if q < 30426187 then (q == 30393737) else (q == 30426187)))) else (if q < 30476378 then (if q < 30467107 then (q == 30465835) else (if q < 30469698 then (q == 30467107) else (q == 30469698))) else (if q < 30477104 then (q == 30476378) else (if q < 30489576 then (q == 30477104) else (q == 30489576))))) else (if q < 30644678 then (if q < 30602185 then (if q < 30589303 then (q == 30574312) else (if q < 30601508 then (q == 30589303) else (q == 30601508))) else (if q < 30618875 then (q == 30602185) else (if q < 30624513 then (q == 30618875) else (q == 30624513)))) else (if q < 30685173 then (if q < 30653507 then (q == 30644678) else (if q < 30675176 then (q == 30653507) else (q == 30675176))) else (if q < 30693650 then (q == 30685173) else (if q < 30718687 then (q == 30693650) else (q == 30718687)))))))
private def hit5Block2 (q : ℕ) : Bool := (if q < 31007382 then (if q < 30844922 then (if q < 30785076 then (if q < 30760980 then (if q < 30736445 then (q == 30736104) else (if q < 30753155 then (q == 30736445) else (q == 30753155))) else (if q < 30768516 then (q == 30760980) else (if q < 30778938 then (q == 30768516) else (q == 30778938)))) else (if q < 30810113 then (if q < 30803356 then (q == 30785076) else (if q < 30806022 then (q == 30803356) else (q == 30806022))) else (if q < 30812027 then (q == 30810113) else (if q < 30820110 then (q == 30812027) else (q == 30820110))))) else (if q < 30937616 then (if q < 30903453 then (if q < 30887415 then (q == 30844922) else (if q < 30895917 then (q == 30887415) else (q == 30895917))) else (if q < 30915288 then (q == 30903453) else (if q < 30931978 then (q == 30915288) else (q == 30931978)))) else (if q < 30985642 then (if q < 30942808 then (q == 30937616) else (if q < 30985093 then (q == 30942808) else (q == 30985093))) else (if q < 30988956 then (q == 30985642) else (if q < 30998953 then (q == 30988956) else (q == 30998953)))))) else (if q < 31202578 then (if q < 31078433 then (if q < 31046093 then (if q < 31035940 then (q == 31007382) else (if q < 31041313 then (q == 31035940) else (q == 31041313))) else (if q < 31070897 then (q == 31046093) else (if q < 31077068 then (q == 31070897) else (q == 31077068)))) else (if q < 31123216 then (if q < 31082296 then (q == 31078433) else (if q < 31121944 then (q == 31082296) else (q == 31121944))) else (if q < 31132487 then (q == 31123216) else (if q < 31133213 then (q == 31132487) else (q == 31133213))))) else (if q < 31245412 then (if q < 31231693 then (if q < 31214783 then (q == 31202578) else (if q < 31230421 then (q == 31214783) else (q == 31230421))) else (if q < 31237111 then (q == 31231693) else (if q < 31241690 then (q == 31237111) else (q == 31241690)))) else (if q < 31285137 then (if q < 31257643 then (q == 31245412) else (if q < 31274984 then (q == 31257643) else (q == 31274984))) else (if q < 31321847 then (q == 31285137) else (if q < 31336838 then (q == 31321847) else (q == 31336838)))))))
private def hit5Block3 (q : ℕ) : Bool := (if q < 31692287 then (if q < 31466222 then (if q < 31392213 then (if q < 31355093 then (if q < 31349720 then (q == 31349043) else (if q < 31351230 then (q == 31349720) else (q == 31351230))) else (if q < 31366410 then (q == 31355093) else (if q < 31379184 then (q == 31366410) else (q == 31379184)))) else (if q < 31432708 then (if q < 31420074 then (q == 31392213) else (if q < 31422711 then (q == 31420074) else (q == 31422711))) else (if q < 31436486 then (q == 31432708) else (if q < 31441185 then (q == 31436486) else (q == 31441185))))) else (if q < 31592457 then (if q < 31530073 then (if q < 31500690 then (q == 31466222) else (if q < 31501031 then (q == 31500690) else (q == 31501031))) else (if q < 31544907 then (q == 31530073) else (if q < 31559562 then (q == 31544907) else (q == 31559562)))) else (if q < 31634950 then (if q < 31598917 then (q == 31592457) else (if q < 31601921 then (q == 31598917) else (q == 31601921))) else (if q < 31679844 then (q == 31634950) else (if q < 31692049 then (q == 31679844) else (q == 31692049)))))) else (if q < 31992947 then (if q < 31799190 then (if q < 31778815 then (if q < 31697422 then (q == 31692287) else (if q < 31733177 then (q == 31697422) else (q == 31733177))) else (if q < 31779492 then (q == 31778815) else (if q < 31788848 then (q == 31779492) else (q == 31788848)))) else (if q < 31870918 then (if q < 31841654 then (q == 31799190) else (if q < 31858687 then (q == 31841654) else (q == 31858687))) else (if q < 31913752 then (q == 31870918) else (if q < 31977956 then (q == 31913752) else (q == 31977956))))) else (if q < 32035293 then (if q < 32022229 then (if q < 32005178 then (q == 31992947) else (if q < 32007339 then (q == 32005178) else (q == 32007339))) else (if q < 32022519 then (q == 32022229) else (if q < 32032672 then (q == 32022519) else (q == 32032672)))) else (if q < 32092595 then (if q < 32072430 then (q == 32035293) else (if q < 32088732 then (q == 32072430) else (q == 32088732))) else (if q < 32101424 then (q == 32092595) else (if q < 32115816 then (q == 32101424) else (q == 32115816)))))))
private def hit5Block4 (q : ℕ) : Bool := (if q < 32685028 then (if q < 32392090 then (if q < 32247410 then (if q < 32205711 then (if q < 32126719 then (q == 32119907) else (if q < 32184021 then (q == 32126719) else (q == 32184021))) else (if q < 32213247 then (q == 32205711) else (if q < 32232993 then (q == 32213247) else (q == 32232993)))) else (if q < 32268027 then (if q < 32248566 then (q == 32247410) else (if q < 32258030 then (q == 32248566) else (q == 32258030))) else (if q < 32292442 then (q == 32268027) else (if q < 32348184 then (q == 32292442) else (q == 32348184))))) else (if q < 32518814 then (if q < 32444957 then (if q < 32433010 then (q == 32392090) else (if q < 32443007 then (q == 32433010) else (q == 32443007))) else (if q < 32455299 then (q == 32444957) else (if q < 32483857 then (q == 32455299) else (q == 32483857)))) else (if q < 32569861 then (if q < 32526350 then (q == 32518814) else (if q < 32527027 then (q == 32526350) else (q == 32527027))) else (if q < 32661287 then (q == 32569861) else (if q < 32678338 then (q == 32661287) else (q == 32678338)))))) else (if q < 32863351 then (if q < 32799147 then (if q < 32782828 then (if q < 32769764 then (q == 32685028) else (if q < 32776016 then (q == 32769764) else (q == 32776016))) else (if q < 32793774 then (q == 32782828) else (if q < 32797637 then (q == 32793774) else (q == 32797637)))) else (if q < 32836267 then (if q < 32814327 then (q == 32799147) else (if q < 32819965 then (q == 32814327) else (q == 32819965))) else (if q < 32840130 then (q == 32836267) else (if q < 32861820 then (q == 32840130) else (q == 32861820))))) else (if q < 32889102 then (if q < 32869356 then (if q < 32867442 then (q == 32863351) else (if q < 32867991 then (q == 32867442) else (q == 32867991))) else (if q < 32870628 then (q == 32869356) else (if q < 32880625 then (q == 32870628) else (q == 32880625)))) else (if q < 32960782 then (if q < 32914139 then (q == 32889102) else (if q < 32953246 then (q == 32914139) else (q == 32953246))) else (if q < 32972617 then (q == 32960782) else (if q < 32994945 then (q == 32972617) else (q == 32994945)))))))
private def hit5Block5 (q : ℕ) : Bool := (if q < 33558360 then (if q < 33274562 then (if q < 33139966 then (if q < 33042971 then (if q < 33005565 then (q == 33004293) else (if q < 33015562 then (q == 33005565) else (q == 33015562))) else (if q < 33127761 then (q == 33042971) else (if q < 33139625 then (q == 33127761) else (q == 33139625)))) else (if q < 33190542 then (if q < 33180545 then (q == 33139966) else (if q < 33183136 then (q == 33180545) else (q == 33183136))) else (if q < 33231392 then (q == 33190542) else (if q < 33273885 then (q == 33231392) else (q == 33273885))))) else (if q < 33455256 then (if q < 33412422 then (if q < 33302741 then (q == 33274562) else (if q < 33317396 then (q == 33302741) else (q == 33317396))) else (if q < 33425873 then (q == 33412422) else (if q < 33449883 then (q == 33425873) else (q == 33449883)))) else (if q < 33517299 then (if q < 33470436 then (q == 33455256) else (if q < 33480589 then (q == 33470436) else (q == 33480589))) else (if q < 33523551 then (q == 33517299) else (if q < 33546682 then (q == 33523551) else (q == 33546682)))))) else (if q < 33889688 then (if q < 33740359 then (if q < 33615526 then (if q < 33574636 then (q == 33558360) else (if q < 33609355 then (q == 33574636) else (q == 33609355))) else (if q < 33616891 then (q == 33615526) else (if q < 33661164 then (q == 33616891) else (q == 33661164)))) else (if q < 33796101 then (if q < 33754751 then (q == 33740359) else (if q < 33790506 then (q == 33754751) else (q == 33790506))) else (if q < 33875296 then (q == 33796101) else (if q < 33887501 then (q == 33875296) else (q == 33887501))))) else (if q < 34149924 then (if q < 34050276 then (if q < 33971081 then (q == 33889688) else (if q < 33974944 then (q == 33971081) else (q == 33974944))) else (if q < 34068531 then (q == 34050276) else (if q < 34129759 then (q == 34068531) else (q == 34129759)))) else (if q < 34230745 then (if q < 34173408 then (q == 34149924) else (if q < 34202791 then (q == 34173408) else (q == 34202791))) else (if q < 34241691 then (q == 34230745) else (if q < 34284184 then (q == 34241691) else (q == 34284184)))))))
private def hit5Block6 (q : ℕ) : Bool := (if q < 34946431 then (if q < 34627190 then (if q < 34408699 then (if q < 34317273 then (if q < 34311268 then (q == 34305895) else (if q < 34315359 then (q == 34311268) else (q == 34315359))) else (if q < 34325356 then (q == 34317273) else (if q < 34401163 then (q == 34325356) else (q == 34401163)))) else (if q < 34502286 then (if q < 34442862 then (q == 34408699) else (if q < 34452210 then (q == 34442862) else (q == 34452210))) else (if q < 34512628 then (q == 34502286) else (if q < 34543636 then (q == 34512628) else (q == 34543636))))) else (if q < 34785868 then (if q < 34718616 then (if q < 34628462 then (q == 34627190) else (if q < 34638459 then (q == 34628462) else (q == 34638459))) else (if q < 34722479 then (q == 34718616) else (if q < 34735667 then (q == 34722479) else (q == 34735667)))) else (if q < 34897459 then (if q < 34854966 then (q == 34785868) else (if q < 34877294 then (q == 34854966) else (q == 34877294))) else (if q < 34897800 then (q == 34897459) else (if q < 34925320 then (q == 34897800) else (q == 34925320)))))) else (if q < 35238423 then (if q < 35064808 then (if q < 34989226 then (if q < 34971468 then (q == 34946431) else (if q < 34981465 then (q == 34971468) else (q == 34981465))) else (if q < 35057272 then (q == 34989226) else (if q < 35062894 then (q == 35057272) else (q == 35062894)))) else (if q < 35185090 then (if q < 35072891 then (q == 35064808) else (if q < 35156234 then (q == 35072891) else (q == 35156234))) else (if q < 35197295 then (q == 35185090) else (if q < 35199745 then (q == 35197295) else (q == 35199745))))) else (if q < 35498193 then (if q < 35374725 then (if q < 35332232 then (q == 35238423) else (if q < 35337605 then (q == 35332232) else (q == 35337605))) else (if q < 35418998 then (q == 35374725) else (if q < 35483202 then (q == 35418998) else (q == 35483202)))) else (if q < 35527765 then (if q < 35511075 then (q == 35498193) else (if q < 35512585 then (q == 35511075) else (q == 35512585))) else (if q < 35533403 then (q == 35527765) else (if q < 35581429 then (q == 35533403) else (q == 35581429)))))))
private def hit5Block7 (q : ℕ) : Bool := (if q < 36588734 then (if q < 36075107 then (if q < 35841199 then (if q < 35729000 then (if q < 35672855 then (q == 35645335) else (if q < 35719003 then (q == 35672855) else (q == 35719003))) else (if q < 35753812 then (q == 35729000) else (if q < 35812343 then (q == 35753812) else (q == 35812343)))) else (if q < 35944830 then (if q < 35853430 then (q == 35841199) else (if q < 35932625 then (q == 35853430) else (q == 35932625))) else (if q < 35950203 then (q == 35944830) else (if q < 36032273 then (q == 35950203) else (q == 36032273))))) else (if q < 36325211 then (if q < 36230737 then (if q < 36085140 then (q == 36075107) else (if q < 36166533 then (q == 36085140) else (q == 36166533))) else (if q < 36260120 then (q == 36230737) else (if q < 36288074 then (q == 36260120) else (q == 36288074)))) else (if q < 36509539 then (if q < 36328964 then (q == 36325211) else (if q < 36374602 then (q == 36328964) else (q == 36374602))) else (if q < 36510811 then (q == 36509539) else (if q < 36520808 then (q == 36510811) else (q == 36520808)))))) else (if q < 37120772 then (if q < 36914068 then (if q < 36779808 then (if q < 36600965 then (q == 36588734) else (if q < 36688382 then (q == 36600965) else (q == 36688382))) else (if q < 36780149 then (q == 36779808) else (if q < 36822642 then (q == 36780149) else (q == 36822642)))) else (if q < 36981320 then (if q < 36931119 then (q == 36914068) else (if q < 36955129 then (q == 36931119) else (q == 36955129))) else (if q < 37028797 then (q == 36981320) else (if q < 37114601 then (q == 37028797) else (q == 37114601))))) else (if q < 37380542 then (if q < 37166920 then (if q < 37122137 then (q == 37120772) else (if q < 37165648 then (q == 37122137) else (q == 37165648))) else (if q < 37176917 then (q == 37166920) else (if q < 37257074 then (q == 37176917) else (q == 37257074)))) else (if q < 37435917 then (if q < 37392747 then (q == 37380542) else (if q < 37394934 then (q == 37392747) else (q == 37394934))) else (if q < 37527684 then (q == 37435917) else (if q < 37570177 then (q == 37527684) else (q == 37570177)))))))
private def hit5Block8 (q : ℕ) : Bool := (if q < 39493587 then (if q < 38570054 then (if q < 37957456 then (if q < 37776881 then (if q < 37702664 then (q == 37678654) else (if q < 37708037 then (q == 37702664) else (q == 37708037))) else (if q < 37869672 then (q == 37776881) else (if q < 37913183 then (q == 37869672) else (q == 37913183)))) else (if q < 38051043 then (if q < 38036651 then (q == 37957456) else (if q < 38048882 then (q == 38036651) else (q == 38048882))) else (if q < 38132436 then (q == 38051043) else (if q < 38142469 then (q == 38132436) else (q == 38142469))))) else (if q < 39150581 then (if q < 38837478 then (if q < 38704991 then (q == 38570054) else (if q < 38798578 then (q == 38704991) else (q == 38798578))) else (if q < 38879971 then (q == 38837478) else (if q < 39038649 then (q == 38879971) else (q == 39038649)))) else (if q < 39317589 then (if q < 39224249 then (q == 39150581) else (if q < 39234246 then (q == 39224249) else (q == 39234246))) else (if q < 39361100 then (q == 39317589) else (if q < 39452526 then (q == 39361100) else (q == 39452526)))))) else (if q < 41032930 then (if q < 40093980 then (if q < 39627506 then (if q < 39585013 then (q == 39493587) else (if q < 39590386 then (q == 39585013) else (q == 39590386))) else (if q < 39834210 then (q == 39627506) else (if q < 40014785 then (q == 39834210) else (q == 40014785)))) else (if q < 40327888 then (if q < 40241122 then (q == 40093980) else (if q < 40246495 then (q == 40241122) else (q == 40246495))) else (if q < 40670894 then (q == 40327888) else (if q < 40762320 then (q == 40670894) else (q == 40762320))))) else (if q < 42210237 then (if q < 41509855 then (if q < 41075423 then (q == 41032930) else (if q < 41418429 then (q == 41075423) else (q == 41418429))) else (if q < 41689039 then (q == 41509855) else (if q < 42165964 then (q == 41689039) else (q == 42165964)))) else (if q < 42957772 then (if q < 42303824 then (q == 42210237) else (if q < 42866346 then (q == 42303824) else (q == 42866346))) else (if q < 43613881 then (q == 42957772) else (if q < 43746368 then (q == 43613881) else (q == 43746368)))))))
private def hit5Block9 (q : ℕ) : Bool := (if q < 45671210 then (q == 44923675) else (q == 45671210))
private def hit5 (q : ℕ) : Bool := (if q < 33004293 then (if q < 30736104 then (if q < 30069390 then hit5Block0 q else hit5Block1 q) else (if q < 31349043 then hit5Block2 q else (if q < 32119907 then hit5Block3 q else hit5Block4 q))) else (if q < 35645335 then (if q < 34305895 then hit5Block5 q else hit5Block6 q) else (if q < 37678654 then hit5Block7 q else (if q < 44923675 then hit5Block8 q else hit5Block9 q))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 140582102 29373438 hit5) (upCost.drop 0) 5 44958726 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan hit5 (downCost.drop 6) 4 45671210 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan hit5 (downCost.drop 6) 3 36087379 9583831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan hit5 (downCost.drop 5) 4 45671210 0 = false := by
  change scan hit5 (9583831 :: downCost.drop 6) 4 45671210 0 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 6) 4 45671210 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan hit5 (downCost.drop 7) 3 37160630 8510580 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan hit5 (downCost.drop 7) 2 27382393 18288817 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan hit5 (downCost.drop 6) 3 37160630 8510580 = false := by
  change scan hit5 (9778237 :: downCost.drop 7) 3 37160630 8510580 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 7) 3 37160630 8510580
    (by decide) (by decide) down5Chunk3 down5Chunk4

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan hit5 (downCost.drop 6) 2 27576799 18094411 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan hit5 (downCost.drop 5) 3 37160630 8510580 = false := by
  change scan hit5 (9583831 :: downCost.drop 6) 3 37160630 8510580 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 6) 3 37160630 8510580
    (by decide) (by decide) down5Chunk5 down5Chunk6

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan hit5 (downCost.drop 4) 4 45671210 0 = false := by
  change scan hit5 (8510580 :: downCost.drop 5) 4 45671210 0 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 5) 4 45671210 0
    (by decide) (by decide) down5Chunk2 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan hit5 (downCost.drop 8) 3 37396566 8274644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan hit5 (downCost.drop 8) 2 27072993 18598217 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan hit5 (downCost.drop 7) 3 37396566 8274644 = false := by
  change scan hit5 (10323573 :: downCost.drop 8) 3 37396566 8274644 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 8) 3 37396566 8274644
    (by decide) (by decide) down5Chunk9 down5Chunk10

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan hit5 (downCost.drop 7) 2 27618329 18052881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan hit5 (downCost.drop 6) 3 37396566 8274644 = false := by
  change scan hit5 (9778237 :: downCost.drop 7) 3 37396566 8274644 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 7) 3 37396566 8274644
    (by decide) (by decide) down5Chunk11 down5Chunk12

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan hit5 (downCost.drop 6) 2 27812735 17858475 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan hit5 (downCost.drop 5) 3 37396566 8274644 = false := by
  change scan hit5 (9583831 :: downCost.drop 6) 3 37396566 8274644 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 6) 3 37396566 8274644
    (by decide) (by decide) down5Chunk13 down5Chunk14

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan hit5 (downCost.drop 10) 2 28885986 16785224 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan hit5 (downCost.drop 10) 1 17771441 27899769 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan hit5 (downCost.drop 9) 2 28885986 16785224 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 2 28885986 16785224 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 2 28885986 16785224
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan hit5 (downCost.drop 9) 1 18070960 27600250 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan hit5 (downCost.drop 8) 2 28885986 16785224 = false := by
  change scan hit5 (10815026 :: downCost.drop 9) 2 28885986 16785224 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 9) 2 28885986 16785224
    (by decide) (by decide) down5Chunk18 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan hit5 (downCost.drop 8) 1 18562413 27108797 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan hit5 (downCost.drop 7) 2 28885986 16785224 = false := by
  change scan hit5 (10323573 :: downCost.drop 8) 2 28885986 16785224 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 8) 2 28885986 16785224
    (by decide) (by decide) down5Chunk20 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan hit5 (downCost.drop 7) 1 19107749 26563461 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan hit5 (downCost.drop 6) 2 28885986 16785224 = false := by
  change scan hit5 (9778237 :: downCost.drop 7) 2 28885986 16785224 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 7) 2 28885986 16785224
    (by decide) (by decide) down5Chunk22 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan hit5 (downCost.drop 6) 1 19302155 26369055 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan hit5 (downCost.drop 5) 2 28885986 16785224 = false := by
  change scan hit5 (9583831 :: downCost.drop 6) 2 28885986 16785224 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 6) 2 28885986 16785224
    (by decide) (by decide) down5Chunk24 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan hit5 (downCost.drop 4) 3 37396566 8274644 = false := by
  change scan hit5 (8510580 :: downCost.drop 5) 3 37396566 8274644 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 5) 3 37396566 8274644
    (by decide) (by decide) down5Chunk15 down5Chunk26

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan hit5 (downCost.drop 3) 4 45671210 0 = false := by
  change scan hit5 (8274644 :: downCost.drop 4) 4 45671210 0 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 4) 4 45671210 0
    (by decide) (by decide) down5Chunk8 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan hit5 (downCost.drop 8) 3 37890943 7780267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan hit5 (downCost.drop 8) 2 27567370 18103840 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan hit5 (downCost.drop 7) 3 37890943 7780267 = false := by
  change scan hit5 (10323573 :: downCost.drop 8) 3 37890943 7780267 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 8) 3 37890943 7780267
    (by decide) (by decide) down5Chunk29 down5Chunk30

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan hit5 (downCost.drop 10) 2 28112706 17558504 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan hit5 (downCost.drop 10) 1 16998161 28673049 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan hit5 (downCost.drop 9) 2 28112706 17558504 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 2 28112706 17558504 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 2 28112706 17558504
    (by decide) (by decide) down5Chunk32 down5Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan hit5 (downCost.drop 9) 1 17297680 28373530 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan hit5 (downCost.drop 8) 2 28112706 17558504 = false := by
  change scan hit5 (10815026 :: downCost.drop 9) 2 28112706 17558504 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 9) 2 28112706 17558504
    (by decide) (by decide) down5Chunk34 down5Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan hit5 (downCost.drop 8) 1 17789133 27882077 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan hit5 (downCost.drop 7) 2 28112706 17558504 = false := by
  change scan hit5 (10323573 :: downCost.drop 8) 2 28112706 17558504 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 8) 2 28112706 17558504
    (by decide) (by decide) down5Chunk36 down5Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan hit5 (downCost.drop 6) 3 37890943 7780267 = false := by
  change scan hit5 (9778237 :: downCost.drop 7) 3 37890943 7780267 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 7) 3 37890943 7780267
    (by decide) (by decide) down5Chunk31 down5Chunk38

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan hit5 (downCost.drop 10) 2 28307112 17364098 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan hit5 (downCost.drop 10) 1 17192567 28478643 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan hit5 (downCost.drop 9) 2 28307112 17364098 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 2 28307112 17364098 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 2 28307112 17364098
    (by decide) (by decide) down5Chunk40 down5Chunk41

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan hit5 (downCost.drop 9) 1 17492086 28179124 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan hit5 (downCost.drop 8) 2 28307112 17364098 = false := by
  change scan hit5 (10815026 :: downCost.drop 9) 2 28307112 17364098 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 9) 2 28307112 17364098
    (by decide) (by decide) down5Chunk42 down5Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan hit5 (downCost.drop 8) 1 17983539 27687671 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan hit5 (downCost.drop 7) 2 28307112 17364098 = false := by
  change scan hit5 (10323573 :: downCost.drop 8) 2 28307112 17364098 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 8) 2 28307112 17364098
    (by decide) (by decide) down5Chunk44 down5Chunk45

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan hit5 (downCost.drop 7) 1 18528875 27142335 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan hit5 (downCost.drop 6) 2 28307112 17364098 = false := by
  change scan hit5 (9778237 :: downCost.drop 7) 2 28307112 17364098 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 7) 2 28307112 17364098
    (by decide) (by decide) down5Chunk46 down5Chunk47

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan hit5 (downCost.drop 5) 3 37890943 7780267 = false := by
  change scan hit5 (9583831 :: downCost.drop 6) 3 37890943 7780267 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 6) 3 37890943 7780267
    (by decide) (by decide) down5Chunk39 down5Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan hit5 (downCost.drop 10) 2 29380363 16290847 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan hit5 (downCost.drop 10) 1 18265818 27405392 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan hit5 (downCost.drop 9) 2 29380363 16290847 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 2 29380363 16290847 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 2 29380363 16290847
    (by decide) (by decide) down5Chunk50 down5Chunk51

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan hit5 (downCost.drop 9) 1 18565337 27105873 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan hit5 (downCost.drop 8) 2 29380363 16290847 = false := by
  change scan hit5 (10815026 :: downCost.drop 9) 2 29380363 16290847 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 9) 2 29380363 16290847
    (by decide) (by decide) down5Chunk52 down5Chunk53

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan hit5 (downCost.drop 8) 1 19056790 26614420 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan hit5 (downCost.drop 7) 2 29380363 16290847 = false := by
  change scan hit5 (10323573 :: downCost.drop 8) 2 29380363 16290847 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 8) 2 29380363 16290847
    (by decide) (by decide) down5Chunk54 down5Chunk55

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan hit5 (downCost.drop 7) 1 19602126 26069084 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan hit5 (downCost.drop 6) 2 29380363 16290847 = false := by
  change scan hit5 (9778237 :: downCost.drop 7) 2 29380363 16290847 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 7) 2 29380363 16290847
    (by decide) (by decide) down5Chunk56 down5Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan hit5 (downCost.drop 6) 1 19796532 25874678 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan hit5 (downCost.drop 5) 2 29380363 16290847 = false := by
  change scan hit5 (9583831 :: downCost.drop 6) 2 29380363 16290847 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 6) 2 29380363 16290847
    (by decide) (by decide) down5Chunk58 down5Chunk59

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan hit5 (downCost.drop 4) 3 37890943 7780267 = false := by
  change scan hit5 (8510580 :: downCost.drop 5) 3 37890943 7780267 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 5) 3 37890943 7780267
    (by decide) (by decide) down5Chunk49 down5Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan hit5 (downCost.drop 10) 2 29616299 16054911 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan hit5 (downCost.drop 10) 1 18501754 27169456 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan hit5 (downCost.drop 9) 2 29616299 16054911 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 2 29616299 16054911 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 2 29616299 16054911
    (by decide) (by decide) down5Chunk62 down5Chunk63

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan hit5 (downCost.drop 9) 1 18801273 26869937 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan hit5 (downCost.drop 8) 2 29616299 16054911 = false := by
  change scan hit5 (10815026 :: downCost.drop 9) 2 29616299 16054911 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 9) 2 29616299 16054911
    (by decide) (by decide) down5Chunk64 down5Chunk65

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan hit5 (downCost.drop 8) 1 19292726 26378484 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan hit5 (downCost.drop 7) 2 29616299 16054911 = false := by
  change scan hit5 (10323573 :: downCost.drop 8) 2 29616299 16054911 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 8) 2 29616299 16054911
    (by decide) (by decide) down5Chunk66 down5Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan hit5 (downCost.drop 7) 1 19838062 25833148 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan hit5 (downCost.drop 6) 2 29616299 16054911 = false := by
  change scan hit5 (9778237 :: downCost.drop 7) 2 29616299 16054911 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 7) 2 29616299 16054911
    (by decide) (by decide) down5Chunk68 down5Chunk69

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan hit5 (downCost.drop 6) 1 20032468 25638742 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan hit5 (downCost.drop 5) 2 29616299 16054911 = false := by
  change scan hit5 (9583831 :: downCost.drop 6) 2 29616299 16054911 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 6) 2 29616299 16054911
    (by decide) (by decide) down5Chunk70 down5Chunk71

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan hit5 (downCost.drop 5) 1 21105719 24565491 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan hit5 (downCost.drop 4) 2 29616299 16054911 = false := by
  change scan hit5 (8510580 :: downCost.drop 5) 2 29616299 16054911 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 5) 2 29616299 16054911
    (by decide) (by decide) down5Chunk72 down5Chunk73

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan hit5 (downCost.drop 3) 3 37890943 7780267 = false := by
  change scan hit5 (8274644 :: downCost.drop 4) 3 37890943 7780267 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 4) 3 37890943 7780267
    (by decide) (by decide) down5Chunk61 down5Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan hit5 (downCost.drop 2) 4 45671210 0 = false := by
  change scan hit5 (7780267 :: downCost.drop 3) 4 45671210 0 = false
  exact scan_reassemble hit5 7780267 (downCost.drop 3) 4 45671210 0
    (by decide) (by decide) down5Chunk28 down5Chunk75

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan hit5 (downCost.drop 9) 3 38149696 7521514 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan hit5 (downCost.drop 9) 2 27334670 18336540 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan hit5 (downCost.drop 8) 3 38149696 7521514 = false := by
  change scan hit5 (10815026 :: downCost.drop 9) 3 38149696 7521514 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 9) 3 38149696 7521514
    (by decide) (by decide) down5Chunk77 down5Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan hit5 (downCost.drop 8) 2 27826123 17845087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan hit5 (downCost.drop 7) 3 38149696 7521514 = false := by
  change scan hit5 (10323573 :: downCost.drop 8) 3 38149696 7521514 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 8) 3 38149696 7521514
    (by decide) (by decide) down5Chunk79 down5Chunk80

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk82 : scan hit5 (downCost.drop 10) 2 28371459 17299751 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk83 : scan hit5 (downCost.drop 10) 1 17256914 28414296 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk84 : scan hit5 (downCost.drop 9) 2 28371459 17299751 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 2 28371459 17299751 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 2 28371459 17299751
    (by decide) (by decide) down5Chunk82 down5Chunk83

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk85 : scan hit5 (downCost.drop 9) 1 17556433 28114777 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk86 : scan hit5 (downCost.drop 8) 2 28371459 17299751 = false := by
  change scan hit5 (10815026 :: downCost.drop 9) 2 28371459 17299751 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 9) 2 28371459 17299751
    (by decide) (by decide) down5Chunk84 down5Chunk85

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk87 : scan hit5 (downCost.drop 8) 1 18047886 27623324 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk88 : scan hit5 (downCost.drop 7) 2 28371459 17299751 = false := by
  change scan hit5 (10323573 :: downCost.drop 8) 2 28371459 17299751 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 8) 2 28371459 17299751
    (by decide) (by decide) down5Chunk86 down5Chunk87

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk89 : scan hit5 (downCost.drop 6) 3 38149696 7521514 = false := by
  change scan hit5 (9778237 :: downCost.drop 7) 3 38149696 7521514 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 7) 3 38149696 7521514
    (by decide) (by decide) down5Chunk81 down5Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk90 : scan hit5 (downCost.drop 10) 2 28565865 17105345 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk91 : scan hit5 (downCost.drop 10) 1 17451320 28219890 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk92 : scan hit5 (downCost.drop 9) 2 28565865 17105345 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 2 28565865 17105345 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 2 28565865 17105345
    (by decide) (by decide) down5Chunk90 down5Chunk91

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk93 : scan hit5 (downCost.drop 9) 1 17750839 27920371 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk94 : scan hit5 (downCost.drop 8) 2 28565865 17105345 = false := by
  change scan hit5 (10815026 :: downCost.drop 9) 2 28565865 17105345 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 9) 2 28565865 17105345
    (by decide) (by decide) down5Chunk92 down5Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk95 : scan hit5 (downCost.drop 8) 1 18242292 27428918 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk96 : scan hit5 (downCost.drop 7) 2 28565865 17105345 = false := by
  change scan hit5 (10323573 :: downCost.drop 8) 2 28565865 17105345 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 8) 2 28565865 17105345
    (by decide) (by decide) down5Chunk94 down5Chunk95

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk97 : scan hit5 (downCost.drop 7) 1 18787628 26883582 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk98 : scan hit5 (downCost.drop 6) 2 28565865 17105345 = false := by
  change scan hit5 (9778237 :: downCost.drop 7) 2 28565865 17105345 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 7) 2 28565865 17105345
    (by decide) (by decide) down5Chunk96 down5Chunk97

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk99 : scan hit5 (downCost.drop 5) 3 38149696 7521514 = false := by
  change scan hit5 (9583831 :: downCost.drop 6) 3 38149696 7521514 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 6) 3 38149696 7521514
    (by decide) (by decide) down5Chunk89 down5Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk100 : scan hit5 (downCost.drop 10) 2 29639116 16032094 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk101 : scan hit5 (downCost.drop 10) 1 18524571 27146639 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk102 : scan hit5 (downCost.drop 9) 2 29639116 16032094 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 2 29639116 16032094 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 2 29639116 16032094
    (by decide) (by decide) down5Chunk100 down5Chunk101

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk103 : scan hit5 (downCost.drop 9) 1 18824090 26847120 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk104 : scan hit5 (downCost.drop 8) 2 29639116 16032094 = false := by
  change scan hit5 (10815026 :: downCost.drop 9) 2 29639116 16032094 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 9) 2 29639116 16032094
    (by decide) (by decide) down5Chunk102 down5Chunk103

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk105 : scan hit5 (downCost.drop 8) 1 19315543 26355667 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk106 : scan hit5 (downCost.drop 7) 2 29639116 16032094 = false := by
  change scan hit5 (10323573 :: downCost.drop 8) 2 29639116 16032094 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 8) 2 29639116 16032094
    (by decide) (by decide) down5Chunk104 down5Chunk105

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk107 : scan hit5 (downCost.drop 7) 1 19860879 25810331 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk108 : scan hit5 (downCost.drop 6) 2 29639116 16032094 = false := by
  change scan hit5 (9778237 :: downCost.drop 7) 2 29639116 16032094 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 7) 2 29639116 16032094
    (by decide) (by decide) down5Chunk106 down5Chunk107

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk109 : scan hit5 (downCost.drop 6) 1 20055285 25615925 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk110 : scan hit5 (downCost.drop 5) 2 29639116 16032094 = false := by
  change scan hit5 (9583831 :: downCost.drop 6) 2 29639116 16032094 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 6) 2 29639116 16032094
    (by decide) (by decide) down5Chunk108 down5Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk111 : scan hit5 (downCost.drop 4) 3 38149696 7521514 = false := by
  change scan hit5 (8510580 :: downCost.drop 5) 3 38149696 7521514 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 5) 3 38149696 7521514
    (by decide) (by decide) down5Chunk99 down5Chunk110

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk112 : scan hit5 (downCost.drop 10) 2 29875052 15796158 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk113 : scan hit5 (downCost.drop 10) 1 18760507 26910703 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk114 : scan hit5 (downCost.drop 9) 2 29875052 15796158 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 2 29875052 15796158 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 2 29875052 15796158
    (by decide) (by decide) down5Chunk112 down5Chunk113

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk115 : scan hit5 (downCost.drop 9) 1 19060026 26611184 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk116 : scan hit5 (downCost.drop 8) 2 29875052 15796158 = false := by
  change scan hit5 (10815026 :: downCost.drop 9) 2 29875052 15796158 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 9) 2 29875052 15796158
    (by decide) (by decide) down5Chunk114 down5Chunk115

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk117 : scan hit5 (downCost.drop 8) 1 19551479 26119731 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk118 : scan hit5 (downCost.drop 7) 2 29875052 15796158 = false := by
  change scan hit5 (10323573 :: downCost.drop 8) 2 29875052 15796158 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 8) 2 29875052 15796158
    (by decide) (by decide) down5Chunk116 down5Chunk117

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk119 : scan hit5 (downCost.drop 7) 1 20096815 25574395 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk120 : scan hit5 (downCost.drop 6) 2 29875052 15796158 = false := by
  change scan hit5 (9778237 :: downCost.drop 7) 2 29875052 15796158 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 7) 2 29875052 15796158
    (by decide) (by decide) down5Chunk118 down5Chunk119

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk121 : scan hit5 (downCost.drop 6) 1 20291221 25379989 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk122 : scan hit5 (downCost.drop 5) 2 29875052 15796158 = false := by
  change scan hit5 (9583831 :: downCost.drop 6) 2 29875052 15796158 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 6) 2 29875052 15796158
    (by decide) (by decide) down5Chunk120 down5Chunk121

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk123 : scan hit5 (downCost.drop 5) 1 21364472 24306738 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk124 : scan hit5 (downCost.drop 4) 2 29875052 15796158 = false := by
  change scan hit5 (8510580 :: downCost.drop 5) 2 29875052 15796158 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 5) 2 29875052 15796158
    (by decide) (by decide) down5Chunk122 down5Chunk123

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk125 : scan hit5 (downCost.drop 3) 3 38149696 7521514 = false := by
  change scan hit5 (8274644 :: downCost.drop 4) 3 38149696 7521514 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 4) 3 38149696 7521514
    (by decide) (by decide) down5Chunk111 down5Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk126 : scan hit5 (downCost.drop 10) 2 30369429 15301781 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk127 : scan hit5 (downCost.drop 10) 1 19254884 26416326 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk128 : scan hit5 (downCost.drop 9) 2 30369429 15301781 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 2 30369429 15301781 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 2 30369429 15301781
    (by decide) (by decide) down5Chunk126 down5Chunk127

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk129 : scan hit5 (downCost.drop 9) 1 19554403 26116807 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk130 : scan hit5 (downCost.drop 8) 2 30369429 15301781 = false := by
  change scan hit5 (10815026 :: downCost.drop 9) 2 30369429 15301781 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 9) 2 30369429 15301781
    (by decide) (by decide) down5Chunk128 down5Chunk129

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk131 : scan hit5 (downCost.drop 8) 1 20045856 25625354 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk132 : scan hit5 (downCost.drop 7) 2 30369429 15301781 = false := by
  change scan hit5 (10323573 :: downCost.drop 8) 2 30369429 15301781 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 8) 2 30369429 15301781
    (by decide) (by decide) down5Chunk130 down5Chunk131

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk133 : scan hit5 (downCost.drop 7) 1 20591192 25080018 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk134 : scan hit5 (downCost.drop 6) 2 30369429 15301781 = false := by
  change scan hit5 (9778237 :: downCost.drop 7) 2 30369429 15301781 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 7) 2 30369429 15301781
    (by decide) (by decide) down5Chunk132 down5Chunk133

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk135 : scan hit5 (downCost.drop 6) 1 20785598 24885612 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk136 : scan hit5 (downCost.drop 5) 2 30369429 15301781 = false := by
  change scan hit5 (9583831 :: downCost.drop 6) 2 30369429 15301781 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 6) 2 30369429 15301781
    (by decide) (by decide) down5Chunk134 down5Chunk135

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk137 : scan hit5 (downCost.drop 5) 1 21858849 23812361 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk138 : scan hit5 (downCost.drop 4) 2 30369429 15301781 = false := by
  change scan hit5 (8510580 :: downCost.drop 5) 2 30369429 15301781 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 5) 2 30369429 15301781
    (by decide) (by decide) down5Chunk136 down5Chunk137

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk139 : scan hit5 (downCost.drop 4) 1 22094785 23576425 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk140 : scan hit5 (downCost.drop 3) 2 30369429 15301781 = false := by
  change scan hit5 (8274644 :: downCost.drop 4) 2 30369429 15301781 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 4) 2 30369429 15301781
    (by decide) (by decide) down5Chunk138 down5Chunk139

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk141 : scan hit5 (downCost.drop 2) 3 38149696 7521514 = false := by
  change scan hit5 (7780267 :: downCost.drop 3) 3 38149696 7521514 = false
  exact scan_reassemble hit5 7780267 (downCost.drop 3) 3 38149696 7521514
    (by decide) (by decide) down5Chunk125 down5Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk142 : scan hit5 (downCost.drop 1) 4 45671210 0 = false := by
  change scan hit5 (7521514 :: downCost.drop 2) 4 45671210 0 = false
  exact scan_reassemble hit5 7521514 (downCost.drop 2) 4 45671210 0
    (by decide) (by decide) down5Chunk76 down5Chunk141

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk143 : scan hit5 (downCost.drop 12) 3 39874197 5797013 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk144 : scan hit5 (downCost.drop 12) 2 27984543 17686667 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk145 : scan hit5 (downCost.drop 11) 3 39874197 5797013 = false := by
  change scan hit5 (11889654 :: downCost.drop 12) 3 39874197 5797013 = false
  exact scan_reassemble hit5 11889654 (downCost.drop 12) 3 39874197 5797013
    (by decide) (by decide) down5Chunk143 down5Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk146 : scan hit5 (downCost.drop 11) 2 28349908 17321302 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk147 : scan hit5 (downCost.drop 10) 3 39874197 5797013 = false := by
  change scan hit5 (11524289 :: downCost.drop 11) 3 39874197 5797013 = false
  exact scan_reassemble hit5 11524289 (downCost.drop 11) 3 39874197 5797013
    (by decide) (by decide) down5Chunk145 down5Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk148 : scan hit5 (downCost.drop 10) 2 28759652 16911558 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk149 : scan hit5 (downCost.drop 9) 3 39874197 5797013 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 3 39874197 5797013 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 3 39874197 5797013
    (by decide) (by decide) down5Chunk147 down5Chunk148

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk150 : scan hit5 (downCost.drop 10) 2 29059171 16612039 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk151 : scan hit5 (downCost.drop 10) 1 17944626 27726584 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk152 : scan hit5 (downCost.drop 9) 2 29059171 16612039 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 2 29059171 16612039 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 2 29059171 16612039
    (by decide) (by decide) down5Chunk150 down5Chunk151

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk153 : scan hit5 (downCost.drop 8) 3 39874197 5797013 = false := by
  change scan hit5 (10815026 :: downCost.drop 9) 3 39874197 5797013 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 9) 3 39874197 5797013
    (by decide) (by decide) down5Chunk149 down5Chunk152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk154 : scan hit5 (downCost.drop 10) 2 29550624 16120586 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk155 : scan hit5 (downCost.drop 10) 1 18436079 27235131 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk156 : scan hit5 (downCost.drop 9) 2 29550624 16120586 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 2 29550624 16120586 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 2 29550624 16120586
    (by decide) (by decide) down5Chunk154 down5Chunk155

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk157 : scan hit5 (downCost.drop 9) 1 18735598 26935612 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk158 : scan hit5 (downCost.drop 8) 2 29550624 16120586 = false := by
  change scan hit5 (10815026 :: downCost.drop 9) 2 29550624 16120586 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 9) 2 29550624 16120586
    (by decide) (by decide) down5Chunk156 down5Chunk157

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk159 : scan hit5 (downCost.drop 7) 3 39874197 5797013 = false := by
  change scan hit5 (10323573 :: downCost.drop 8) 3 39874197 5797013 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 8) 3 39874197 5797013
    (by decide) (by decide) down5Chunk153 down5Chunk158

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk160 : scan hit5 (downCost.drop 10) 2 30095960 15575250 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk161 : scan hit5 (downCost.drop 10) 1 18981415 26689795 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk162 : scan hit5 (downCost.drop 9) 2 30095960 15575250 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 2 30095960 15575250 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 2 30095960 15575250
    (by decide) (by decide) down5Chunk160 down5Chunk161

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk163 : scan hit5 (downCost.drop 9) 1 19280934 26390276 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk164 : scan hit5 (downCost.drop 8) 2 30095960 15575250 = false := by
  change scan hit5 (10815026 :: downCost.drop 9) 2 30095960 15575250 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 9) 2 30095960 15575250
    (by decide) (by decide) down5Chunk162 down5Chunk163

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk165 : scan hit5 (downCost.drop 8) 1 19772387 25898823 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk166 : scan hit5 (downCost.drop 7) 2 30095960 15575250 = false := by
  change scan hit5 (10323573 :: downCost.drop 8) 2 30095960 15575250 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 8) 2 30095960 15575250
    (by decide) (by decide) down5Chunk164 down5Chunk165

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk167 : scan hit5 (downCost.drop 6) 3 39874197 5797013 = false := by
  change scan hit5 (9778237 :: downCost.drop 7) 3 39874197 5797013 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 7) 3 39874197 5797013
    (by decide) (by decide) down5Chunk159 down5Chunk166

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk168 : scan hit5 (downCost.drop 10) 2 30290366 15380844 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk169 : scan hit5 (downCost.drop 10) 1 19175821 26495389 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk170 : scan hit5 (downCost.drop 9) 2 30290366 15380844 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 2 30290366 15380844 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 2 30290366 15380844
    (by decide) (by decide) down5Chunk168 down5Chunk169

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk171 : scan hit5 (downCost.drop 9) 1 19475340 26195870 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk172 : scan hit5 (downCost.drop 8) 2 30290366 15380844 = false := by
  change scan hit5 (10815026 :: downCost.drop 9) 2 30290366 15380844 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 9) 2 30290366 15380844
    (by decide) (by decide) down5Chunk170 down5Chunk171

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk173 : scan hit5 (downCost.drop 8) 1 19966793 25704417 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk174 : scan hit5 (downCost.drop 7) 2 30290366 15380844 = false := by
  change scan hit5 (10323573 :: downCost.drop 8) 2 30290366 15380844 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 8) 2 30290366 15380844
    (by decide) (by decide) down5Chunk172 down5Chunk173

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk175 : scan hit5 (downCost.drop 7) 1 20512129 25159081 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk176 : scan hit5 (downCost.drop 6) 2 30290366 15380844 = false := by
  change scan hit5 (9778237 :: downCost.drop 7) 2 30290366 15380844 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 7) 2 30290366 15380844
    (by decide) (by decide) down5Chunk174 down5Chunk175

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk177 : scan hit5 (downCost.drop 5) 3 39874197 5797013 = false := by
  change scan hit5 (9583831 :: downCost.drop 6) 3 39874197 5797013 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 6) 3 39874197 5797013
    (by decide) (by decide) down5Chunk167 down5Chunk176

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk178 : scan hit5 (downCost.drop 10) 2 31363617 14307593 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk179 : scan hit5 (downCost.drop 10) 1 20249072 25422138 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk180 : scan hit5 (downCost.drop 9) 2 31363617 14307593 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 2 31363617 14307593 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 2 31363617 14307593
    (by decide) (by decide) down5Chunk178 down5Chunk179

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk181 : scan hit5 (downCost.drop 9) 1 20548591 25122619 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk182 : scan hit5 (downCost.drop 8) 2 31363617 14307593 = false := by
  change scan hit5 (10815026 :: downCost.drop 9) 2 31363617 14307593 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 9) 2 31363617 14307593
    (by decide) (by decide) down5Chunk180 down5Chunk181

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk183 : scan hit5 (downCost.drop 8) 1 21040044 24631166 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk184 : scan hit5 (downCost.drop 7) 2 31363617 14307593 = false := by
  change scan hit5 (10323573 :: downCost.drop 8) 2 31363617 14307593 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 8) 2 31363617 14307593
    (by decide) (by decide) down5Chunk182 down5Chunk183

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk185 : scan hit5 (downCost.drop 7) 1 21585380 24085830 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk186 : scan hit5 (downCost.drop 6) 2 31363617 14307593 = false := by
  change scan hit5 (9778237 :: downCost.drop 7) 2 31363617 14307593 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 7) 2 31363617 14307593
    (by decide) (by decide) down5Chunk184 down5Chunk185

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk187 : scan hit5 (downCost.drop 6) 1 21779786 23891424 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk188 : scan hit5 (downCost.drop 5) 2 31363617 14307593 = false := by
  change scan hit5 (9583831 :: downCost.drop 6) 2 31363617 14307593 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 6) 2 31363617 14307593
    (by decide) (by decide) down5Chunk186 down5Chunk187

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk189 : scan hit5 (downCost.drop 4) 3 39874197 5797013 = false := by
  change scan hit5 (8510580 :: downCost.drop 5) 3 39874197 5797013 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 5) 3 39874197 5797013
    (by decide) (by decide) down5Chunk177 down5Chunk188

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk190 : scan hit5 (downCost.drop 10) 2 31599553 14071657 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk191 : scan hit5 (downCost.drop 10) 1 20485008 25186202 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk192 : scan hit5 (downCost.drop 9) 2 31599553 14071657 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 2 31599553 14071657 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 2 31599553 14071657
    (by decide) (by decide) down5Chunk190 down5Chunk191

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk193 : scan hit5 (downCost.drop 9) 1 20784527 24886683 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk194 : scan hit5 (downCost.drop 8) 2 31599553 14071657 = false := by
  change scan hit5 (10815026 :: downCost.drop 9) 2 31599553 14071657 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 9) 2 31599553 14071657
    (by decide) (by decide) down5Chunk192 down5Chunk193

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk195 : scan hit5 (downCost.drop 8) 1 21275980 24395230 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk196 : scan hit5 (downCost.drop 7) 2 31599553 14071657 = false := by
  change scan hit5 (10323573 :: downCost.drop 8) 2 31599553 14071657 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 8) 2 31599553 14071657
    (by decide) (by decide) down5Chunk194 down5Chunk195

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk197 : scan hit5 (downCost.drop 7) 1 21821316 23849894 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk198 : scan hit5 (downCost.drop 6) 2 31599553 14071657 = false := by
  change scan hit5 (9778237 :: downCost.drop 7) 2 31599553 14071657 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 7) 2 31599553 14071657
    (by decide) (by decide) down5Chunk196 down5Chunk197

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk199 : scan hit5 (downCost.drop 6) 1 22015722 23655488 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk200 : scan hit5 (downCost.drop 5) 2 31599553 14071657 = false := by
  change scan hit5 (9583831 :: downCost.drop 6) 2 31599553 14071657 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 6) 2 31599553 14071657
    (by decide) (by decide) down5Chunk198 down5Chunk199

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk201 : scan hit5 (downCost.drop 5) 1 23088973 22582237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk202 : scan hit5 (downCost.drop 4) 2 31599553 14071657 = false := by
  change scan hit5 (8510580 :: downCost.drop 5) 2 31599553 14071657 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 5) 2 31599553 14071657
    (by decide) (by decide) down5Chunk200 down5Chunk201

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk203 : scan hit5 (downCost.drop 3) 3 39874197 5797013 = false := by
  change scan hit5 (8274644 :: downCost.drop 4) 3 39874197 5797013 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 4) 3 39874197 5797013
    (by decide) (by decide) down5Chunk189 down5Chunk202

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk204 : scan hit5 (downCost.drop 10) 2 32093930 13577280 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk205 : scan hit5 (downCost.drop 10) 1 20979385 24691825 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk206 : scan hit5 (downCost.drop 9) 2 32093930 13577280 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 2 32093930 13577280 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 2 32093930 13577280
    (by decide) (by decide) down5Chunk204 down5Chunk205

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk207 : scan hit5 (downCost.drop 9) 1 21278904 24392306 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk208 : scan hit5 (downCost.drop 8) 2 32093930 13577280 = false := by
  change scan hit5 (10815026 :: downCost.drop 9) 2 32093930 13577280 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 9) 2 32093930 13577280
    (by decide) (by decide) down5Chunk206 down5Chunk207

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk209 : scan hit5 (downCost.drop 8) 1 21770357 23900853 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk210 : scan hit5 (downCost.drop 7) 2 32093930 13577280 = false := by
  change scan hit5 (10323573 :: downCost.drop 8) 2 32093930 13577280 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 8) 2 32093930 13577280
    (by decide) (by decide) down5Chunk208 down5Chunk209

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk211 : scan hit5 (downCost.drop 7) 1 22315693 23355517 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk212 : scan hit5 (downCost.drop 6) 2 32093930 13577280 = false := by
  change scan hit5 (9778237 :: downCost.drop 7) 2 32093930 13577280 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 7) 2 32093930 13577280
    (by decide) (by decide) down5Chunk210 down5Chunk211

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk213 : scan hit5 (downCost.drop 6) 1 22510099 23161111 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk214 : scan hit5 (downCost.drop 5) 2 32093930 13577280 = false := by
  change scan hit5 (9583831 :: downCost.drop 6) 2 32093930 13577280 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 6) 2 32093930 13577280
    (by decide) (by decide) down5Chunk212 down5Chunk213

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk215 : scan hit5 (downCost.drop 5) 1 23583350 22087860 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk216 : scan hit5 (downCost.drop 4) 2 32093930 13577280 = false := by
  change scan hit5 (8510580 :: downCost.drop 5) 2 32093930 13577280 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 5) 2 32093930 13577280
    (by decide) (by decide) down5Chunk214 down5Chunk215

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk217 : scan hit5 (downCost.drop 4) 1 23819286 21851924 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk218 : scan hit5 (downCost.drop 3) 2 32093930 13577280 = false := by
  change scan hit5 (8274644 :: downCost.drop 4) 2 32093930 13577280 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 4) 2 32093930 13577280
    (by decide) (by decide) down5Chunk216 down5Chunk217

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk219 : scan hit5 (downCost.drop 2) 3 39874197 5797013 = false := by
  change scan hit5 (7780267 :: downCost.drop 3) 3 39874197 5797013 = false
  exact scan_reassemble hit5 7780267 (downCost.drop 3) 3 39874197 5797013
    (by decide) (by decide) down5Chunk203 down5Chunk218

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk220 : scan hit5 (downCost.drop 10) 2 32352683 13318527 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk221 : scan hit5 (downCost.drop 10) 1 21238138 24433072 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk222 : scan hit5 (downCost.drop 9) 2 32352683 13318527 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 2 32352683 13318527 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 2 32352683 13318527
    (by decide) (by decide) down5Chunk220 down5Chunk221

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk223 : scan hit5 (downCost.drop 9) 1 21537657 24133553 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk224 : scan hit5 (downCost.drop 8) 2 32352683 13318527 = false := by
  change scan hit5 (10815026 :: downCost.drop 9) 2 32352683 13318527 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 9) 2 32352683 13318527
    (by decide) (by decide) down5Chunk222 down5Chunk223

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk225 : scan hit5 (downCost.drop 8) 1 22029110 23642100 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk226 : scan hit5 (downCost.drop 7) 2 32352683 13318527 = false := by
  change scan hit5 (10323573 :: downCost.drop 8) 2 32352683 13318527 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 8) 2 32352683 13318527
    (by decide) (by decide) down5Chunk224 down5Chunk225

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk227 : scan hit5 (downCost.drop 7) 1 22574446 23096764 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk228 : scan hit5 (downCost.drop 6) 2 32352683 13318527 = false := by
  change scan hit5 (9778237 :: downCost.drop 7) 2 32352683 13318527 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 7) 2 32352683 13318527
    (by decide) (by decide) down5Chunk226 down5Chunk227

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk229 : scan hit5 (downCost.drop 6) 1 22768852 22902358 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk230 : scan hit5 (downCost.drop 5) 2 32352683 13318527 = false := by
  change scan hit5 (9583831 :: downCost.drop 6) 2 32352683 13318527 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 6) 2 32352683 13318527
    (by decide) (by decide) down5Chunk228 down5Chunk229

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk231 : scan hit5 (downCost.drop 5) 1 23842103 21829107 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk232 : scan hit5 (downCost.drop 4) 2 32352683 13318527 = false := by
  change scan hit5 (8510580 :: downCost.drop 5) 2 32352683 13318527 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 5) 2 32352683 13318527
    (by decide) (by decide) down5Chunk230 down5Chunk231

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk233 : scan hit5 (downCost.drop 4) 1 24078039 21593171 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk234 : scan hit5 (downCost.drop 3) 2 32352683 13318527 = false := by
  change scan hit5 (8274644 :: downCost.drop 4) 2 32352683 13318527 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 4) 2 32352683 13318527
    (by decide) (by decide) down5Chunk232 down5Chunk233

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk235 : scan hit5 (downCost.drop 3) 1 24572416 21098794 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk236 : scan hit5 (downCost.drop 2) 2 32352683 13318527 = false := by
  change scan hit5 (7780267 :: downCost.drop 3) 2 32352683 13318527 = false
  exact scan_reassemble hit5 7780267 (downCost.drop 3) 2 32352683 13318527
    (by decide) (by decide) down5Chunk234 down5Chunk235

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk237 : scan hit5 (downCost.drop 1) 3 39874197 5797013 = false := by
  change scan hit5 (7521514 :: downCost.drop 2) 3 39874197 5797013 = false
  exact scan_reassemble hit5 7521514 (downCost.drop 2) 3 39874197 5797013
    (by decide) (by decide) down5Chunk219 down5Chunk236

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan hit5 (downCost.drop 0) 4 45671210 0 = false := by
  change scan hit5 (5797013 :: downCost.drop 1) 4 45671210 0 = false
  exact scan_reassemble hit5 5797013 (downCost.drop 1) 4 45671210 0
    (by decide) (by decide) down5Chunk142 down5Chunk237

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=4) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 140582102 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 140582102 74332164 4 5 29373438 28660954 downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([5797013,7521514,7780267,8274644] : List ℕ).toFinset downCost.toFinset 4 8274644 29373438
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := SparseExchangePoints.answer
