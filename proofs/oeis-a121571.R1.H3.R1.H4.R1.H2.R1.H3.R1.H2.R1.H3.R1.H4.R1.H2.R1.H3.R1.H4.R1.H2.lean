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
private def hit4 (q : ℕ) : Bool := (if q < 27445872 then (if q < 21940330 then (if q < 19457408 then (if q < 18392250 then (if q < 17695482 then (if q < 17362436 then (if q < 17228176 then (if q < 17211551 then (if q < 17160976 then (q == 17073248) else (if q < 17197604 then (q == 17160976) else (q == 17197604))) else (if q < 17213642 then (q == 17211551) else (if q < 17216252 then (q == 17213642) else (q == 17216252)))) else (if q < 17301709 then (if q < 17257864 then (q == 17228176) else (if q < 17284960 then (q == 17257864) else (q == 17284960))) else (if q < 17349290 then (if q < 17335956 then (q == 17301709) else (q == 17335956)) else (if q < 17351900 then (q == 17349290) else (q == 17351900))))) else (if q < 17528759 then (if q < 17396216 then (if q < 17365980 then (q == 17362436) else (if q < 17379862 then (q == 17365980) else (q == 17379862))) else (if q < 17490254 then (if q < 17475978 then (q == 17396216) else (q == 17475978)) else (if q < 17494117 then (q == 17490254) else (q == 17494117)))) else (if q < 17627289 then (if q < 17584455 then (q == 17528759) else (if q < 17609394 then (q == 17584455) else (q == 17609394))) else (if q < 17648726 then (if q < 17644715 then (q == 17627289) else (q == 17644715)) else (if q < 17669097 then (q == 17648726) else (q == 17669097)))))) else (if q < 18005399 then (if q < 17820783 then (if q < 17778975 then (if q < 17718715 then (q == 17695482) else (if q < 17729357 then (q == 17718715) else (q == 17729357))) else (if q < 17800412 then (if q < 17784374 then (q == 17778975) else (q == 17784374)) else (if q < 17804034 then (q == 17800412) else (q == 17804034)))) else (if q < 17945287 then (if q < 17885027 then (q == 17820783) else (if q < 17911507 then (q == 17885027) else (q == 17911507))) else (if q < 17961698 then (if q < 17957818 then (q == 17945287) else (q == 17957818)) else (if q < 17978447 then (q == 17961698) else (q == 17978447))))) else (if q < 18223941 then (if q < 18146363 then (if q < 18008009 then (q == 18005399) else (if q < 18061721 then (q == 18008009) else (q == 18061721))) else (if q < 18188024 then (if q < 18171275 then (q == 18146363) else (q == 18171275)) else (if q < 18223939 then (q == 18188024) else (q == 18223939)))) else (if q < 18329901 then (if q < 18240564 then (q == 18223941) else (if q < 18240690 then (q == 18240564) else (q == 18240690))) else (if q < 18374824 then (if q < 18362293 then (q == 18329901) else (q == 18362293)) else (if q < 18390161 then (q == 18374824) else (q == 18390161))))))) else (if q < 18918810 then (if q < 18695434 then (if q < 18541136 then (if q < 18476892 then (if q < 18433096 then (q == 18392250) else (if q < 18470770 then (q == 18433096) else (q == 18470770))) else (if q < 18497250 then (q == 18476892) else (if q < 18501804 then (q == 18497250) else (q == 18501804)))) else (if q < 18634556 then (if q < 18549914 then (q == 18541136) else (if q < 18554470 then (q == 18549914) else (q == 18554470))) else (if q < 18672230 then (if q < 18661559 then (q == 18634556) else (q == 18661559)) else (if q < 18692822 then (q == 18672230) else (q == 18692822))))) else (if q < 18810711 then (if q < 18784550 then (if q < 18750451 then (q == 18695434) else (if q < 18783873 then (q == 18750451) else (q == 18783873))) else (if q < 18801299 then (if q < 18797207 then (q == 18784550) else (q == 18797207)) else (if q < 18807167 then (q == 18801299) else (q == 18807167)))) else (if q < 18836539 then (if q < 18823916 then (q == 18810711) else (if q < 18827779 then (q == 18823916) else (q == 18827779))) else (if q < 18877970 then (if q < 18844133 then (q == 18836539) else (q == 18844133)) else (if q < 18896799 then (q == 18877970) else (q == 18896799)))))) else (if q < 19140213 then (if q < 18986010 then (if q < 18935559 then (if q < 18923895 then (q == 18918810) else (if q < 18933577 then (q == 18923895) else (q == 18933577))) else (if q < 18971476 then (if q < 18938171 then (q == 18935559) else (q == 18938171)) else (if q < 18974086 then (q == 18971476) else (q == 18974086)))) else (if q < 19002759 then (if q < 18988225 then (q == 18986010) else (if q < 18990835 then (q == 18988225) else (q == 18990835))) else (if q < 19126879 then (if q < 19079953 then (q == 19002759) else (q == 19079953)) else (if q < 19137696 then (q == 19126879) else (q == 19137696))))) else (if q < 19342289 then (if q < 19248329 then (if q < 19218305 then (q == 19140213) else (if q < 19244785 then (q == 19218305) else (q == 19244785))) else (if q < 19268700 then (if q < 19251951 then (q == 19248329) else (q == 19251951)) else (if q < 19278565 then (q == 19268700) else (q == 19278565)))) else (if q < 19419765 then (if q < 19402549 then (q == 19342289) else (if q < 19406560 then (q == 19402549) else (q == 19406560))) else (if q < 19442969 then (if q < 19423309 then (q == 19419765) else (q == 19423309)) else (if q < 19453316 then (q == 19442969) else (q == 19453316)))))))) else (if q < 20726482 then (if q < 20028712 then (if q < 19736062 then (if q < 19594280 then (if q < 19551446 then (if q < 19480025 then (q == 19457408) else (if q < 19509638 then (q == 19480025) else (q == 19509638))) else (if q < 19558246 then (q == 19551446) else (if q < 19591668 then (q == 19558246) else (q == 19591668)))) else (if q < 19646944 then (if q < 19611706 then (q == 19594280) else (if q < 19644334 then (q == 19611706) else (q == 19644334))) else (if q < 19684618 then (if q < 19666723 then (q == 19646944) else (q == 19666723)) else (if q < 19685706 then (q == 19684618) else (q == 19685706))))) else (if q < 19874414 then (if q < 19810210 then (if q < 19745966 then (q == 19736062) else (if q < 19752811 then (q == 19745966) else (q == 19752811))) else (if q < 19836304 then (if q < 19819555 then (q == 19810210) else (q == 19819555)) else (if q < 19840167 then (q == 19836304) else (q == 19840167)))) else (if q < 19924809 then (if q < 19887748 then (q == 19874414) else (if q < 19890358 then (q == 19887748) else (q == 19890358))) else (if q < 19998398 then (if q < 19968836 then (q == 19924809) else (q == 19968836)) else (if q < 20015147 then (q == 19998398) else (q == 20015147)))))) else (if q < 20419393 then (if q < 20255084 then (if q < 20150084 then (if q < 20029096 then (q == 20028712) else (if q < 20140739 then (q == 20029096) else (q == 20140739))) else (if q < 20207555 then (if q < 20190930 then (q == 20150084) else (q == 20190930)) else (if q < 20228604 then (q == 20207555) else (q == 20228604)))) else (if q < 20307748 then (if q < 20257173 then (q == 20255084) else (if q < 20271833 then (q == 20257173) else (q == 20271833))) else (if q < 20341815 then (if q < 20322832 then (q == 20307748) else (q == 20322832)) else (if q < 20359241 then (q == 20341815) else (q == 20359241))))) else (if q < 20554579 then (if q < 20436142 then (if q < 20423485 then (q == 20419393) else (if q < 20432153 then (q == 20423485) else (q == 20432153))) else (if q < 20492413 then (if q < 20446102 then (q == 20436142) else (q == 20446102)) else (if q < 20516905 then (q == 20492413) else (q == 20516905)))) else (if q < 20585613 then (if q < 20557745 then (q == 20554579) else (if q < 20559133 then (q == 20557745) else (q == 20559133))) else (if q < 20666222 then (if q < 20624945 then (q == 20585613) else (q == 20624945)) else (if q < 20718888 then (q == 20666222) else (q == 20718888))))))) else (if q < 21335665 then (if q < 21006163 then (if q < 20885108 then (if q < 20867682 then (if q < 20776631 then (q == 20726482) else (if q < 20779148 then (q == 20776631) else (q == 20779148))) else (if q < 20868359 then (q == 20867682) else (if q < 20884713 then (q == 20868359) else (q == 20884713)))) else (if q < 20927942 then (if q < 20890886 then (q == 20885108) else (if q < 20901462 then (q == 20890886) else (q == 20901462))) else (if q < 20981224 then (if q < 20976139 then (q == 20927942) else (q == 20976139)) else (if q < 21002619 then (q == 20981224) else (q == 21002619))))) else (if q < 21267472 then (if q < 21041484 then (if q < 21019368 then (q == 21006163) else (if q < 21036399 then (q == 21019368) else (q == 21036399))) else (if q < 21210688 then (if q < 21092251 then (q == 21041484) else (q == 21092251)) else (if q < 21215242 then (q == 21210688) else (q == 21215242)))) else (if q < 21302114 then (if q < 21284221 then (q == 21267472) else (if q < 21288909 then (q == 21284221) else (q == 21288909))) else (if q < 21309280 then (if q < 21305658 then (q == 21302114) else (q == 21305658)) else (if q < 21322331 then (q == 21309280) else (q == 21322331)))))) else (if q < 21637333 then (if q < 21510645 then (if q < 21374997 then (if q < 21362374 then (q == 21335665) else (if q < 21369540 then (q == 21362374) else (q == 21369540))) else (if q < 21474017 then (if q < 21458490 then (q == 21374997) else (q == 21458490)) else (if q < 21476629 then (q == 21474017) else (q == 21476629)))) else (if q < 21541217 then (if q < 21526683 then (q == 21510645) else (if q < 21529293 then (q == 21526683) else (q == 21529293))) else (if q < 21598001 then (if q < 21566967 then (q == 21541217) else (q == 21566967)) else (if q < 21632248 then (q == 21598001) else (q == 21632248))))) else (if q < 21803295 then (if q < 21675477 then (if q < 21648997 then (q == 21637333) else (if q < 21651609 then (q == 21648997) else (q == 21651609))) else (if q < 21786546 then (if q < 21736355 then (q == 21675477) else (q == 21736355)) else (if q < 21789019 then (q == 21786546) else (q == 21789019)))) else (if q < 21880070 then (if q < 21807158 then (q == 21803295) else (if q < 21867539 then (q == 21807158) else (q == 21867539))) else (if q < 21894019 then (if q < 21880747 then (q == 21880070) else (q == 21880747)) else (if q < 21897496 then (q == 21894019) else (q == 21897496))))))))) else (if q < 24607457 then (if q < 23271183 then (if q < 22641554 then (if q < 22274739 then (if q < 22031756 then (if q < 21965389 then (if q < 21958223 then (q == 21940330) else (if q < 21961767 then (q == 21958223) else (q == 21961767))) else (if q < 21982138 then (q == 21965389) else (if q < 22015007 then (q == 21982138) else (q == 22015007)))) else (if q < 22198068 then (if q < 22117075 then (q == 22031756) else (if q < 22181319 then (q == 22117075) else (q == 22181319))) else (if q < 22224164 then (if q < 22223076 then (q == 22198068) else (q == 22223076)) else (if q < 22224548 then (q == 22224164) else (q == 22224548))))) else (if q < 22476722 then (if q < 22374762 then (if q < 22312413 then (q == 22274739) else (if q < 22314502 then (q == 22312413) else (q == 22314502))) else (if q < 22424056 then (if q < 22399144 then (q == 22374762) else (q == 22399144)) else (if q < 22459404 then (q == 22424056) else (q == 22459404)))) else (if q < 22523648 then (if q < 22484316 then (q == 22476722) else (if q < 22507294 then (q == 22484316) else (q == 22507294))) else (if q < 22553605 then (if q < 22536982 then (q == 22523648) else (q == 22536982)) else (if q < 22615074 then (q == 22553605) else (q == 22615074)))))) else (if q < 22985271 then (if q < 22810291 then (if q < 22687865 then (if q < 22642942 then (q == 22641554) else (if q < 22675334 then (q == 22642942) else (q == 22675334))) else (if q < 22767062 then (if q < 22750031 then (q == 22687865) else (q == 22750031)) else (if q < 22783811 then (q == 22767062) else (q == 22783811)))) else (if q < 22948215 then (if q < 22854177 then (q == 22810291) else (if q < 22906407 then (q == 22854177) else (q == 22906407))) else (if q < 22970611 then (if q < 22968522 then (q == 22948215) else (q == 22968522)) else (if q < 22974600 then (q == 22970611) else (q == 22974600))))) else (if q < 23120208 then (if q < 23063492 then (if q < 23008475 then (q == 22985271) else (if q < 23059948 then (q == 23008475) else (q == 23059948))) else (if q < 23096914 then (if q < 23080165 then (q == 23063492) else (q == 23080165)) else (if q < 23097591 then (q == 23096914) else (q == 23097591)))) else (if q < 23231851 then (if q < 23132831 then (q == 23120208) else (if q < 23149580 then (q == 23132831) else (q == 23149580))) else (if q < 23236936 then (if q < 23234463 then (q == 23231851) else (q == 23234463)) else (if q < 23251212 then (q == 23236936) else (q == 23251212))))))) else (if q < 23847738 then (if q < 23533958 then (if q < 23392994 then (if q < 23299051 then (if q < 23284517 then (q == 23271183) else (if q < 23287127 then (q == 23284517) else (q == 23287127))) else (if q < 23324801 then (q == 23299051) else (if q < 23379660 then (q == 23324801) else (q == 23379660)))) else (if q < 23439920 then (if q < 23406140 then (q == 23392994) else (if q < 23425481 then (q == 23406140) else (q == 23425481))) else (if q < 23519682 then (if q < 23514597 then (q == 23439920) else (q == 23514597)) else (if q < 23531346 then (q == 23519682) else (q == 23531346))))) else (if q < 23719601 then (if q < 23604324 then (if q < 23557826 then (q == 23533958) else (if q < 23564992 then (q == 23557826) else (q == 23564992))) else (if q < 23655330 then (if q < 23653942 then (q == 23604324) else (q == 23653942)) else (if q < 23716057 then (q == 23655330) else (q == 23716057)))) else (if q < 23762419 then (if q < 23732806 then (q == 23719601) else (if q < 23756010 then (q == 23732806) else (q == 23756010))) else (if q < 23822679 then (if q < 23793684 then (q == 23762419) else (q == 23793684)) else (if q < 23847061 then (q == 23822679) else (q == 23847061)))))) else (if q < 24190067 then (if q < 23998747 then (if q < 23951348 then (if q < 23864487 then (q == 23847738) else (if q < 23907321 then (q == 23864487) else (q == 23907321))) else (if q < 23981998 then (if q < 23980910 then (q == 23951348) else (q == 23980910)) else (if q < 23997659 then (q == 23981998) else (q == 23997659)))) else (if q < 24072336 then (if q < 24049103 then (q == 23998747) else (if q < 24062991 then (q == 24049103) else (q == 24062991))) else (if q < 24132596 then (if q < 24123251 then (q == 24072336) else (q == 24123251)) else (if q < 24187455 then (q == 24132596) else (q == 24187455))))) else (if q < 24418528 then (if q < 24281877 then (if q < 24265128 then (q == 24190067) else (if q < 24281493 then (q == 24265128) else (q == 24281493))) else (if q < 24341753 then (if q < 24311439 then (q == 24281877) else (q == 24311439)) else (if q < 24405997 then (q == 24341753) else (q == 24405997)))) else (if q < 24520596 then (if q < 24449793 then (q == 24418528) else (if q < 24507865 then (q == 24449793) else (q == 24507865))) else (if q < 24568125 then (if q < 24541645 then (q == 24520596) else (q == 24541645)) else (if q < 24570214 then (q == 24568125) else (q == 24570214)))))))) else (if q < 25947901 then (if q < 25241601 then (if q < 24937602 then (if q < 24736526 then (if q < 24719100 then (if q < 24654856 then (q == 24607457) else (if q < 24698883 then (q == 24654856) else (q == 24698883))) else (if q < 24728445 then (q == 24719100) else (if q < 24732434 then (q == 24728445) else (q == 24732434)))) else (if q < 24850871 then (if q < 24745194 then (q == 24736526) else (if q < 24759143 then (q == 24745194) else (q == 24759143))) else (if q < 24870786 then (if q < 24867620 then (q == 24850871) else (q == 24867620)) else (if q < 24873398 then (q == 24870786) else (q == 24873398))))) else (if q < 25137494 then (if q < 24963736 then (if q < 24937986 then (q == 24937602) else (if q < 24962514 then (q == 24937986) else (q == 24962514))) else (if q < 25015180 then (if q < 24979263 then (q == 24963736) else (q == 24979263)) else (if q < 25031929 then (q == 25015180) else (q == 25031929)))) else (if q < 25180723 then (if q < 25153532 then (q == 25137494) else (if q < 25163974 then (q == 25153532) else (q == 25163974))) else (if q < 25197754 then (if q < 25181400 then (q == 25180723) else (q == 25181400)) else (if q < 25203927 then (q == 25197754) else (q == 25203927)))))) else (if q < 25615155 then (if q < 25463469 then (if q < 25291792 then (if q < 25277516 then (q == 25241601) else (if q < 25289180 then (q == 25277516) else (q == 25289180))) else (if q < 25315660 then (if q < 25294265 then (q == 25291792) else (q == 25294265)) else (if q < 25354992 then (q == 25315660) else (q == 25354992)))) else (if q < 25523729 then (if q < 25486673 then (q == 25463469) else (if q < 25520253 then (q == 25486673) else (q == 25520253))) else (if q < 25598406 then (if q < 25580513 then (q == 25523729) else (q == 25580513)) else (if q < 25601950 then (q == 25598406) else (q == 25601950))))) else (if q < 25729410 then (if q < 25622321 then (if q < 25619845 then (q == 25615155) else (if q < 25620933 then (q == 25619845) else (q == 25620933))) else (if q < 25688038 then (if q < 25635372 then (q == 25622321) else (q == 25635372)) else (if q < 25711271 then (q == 25688038) else (q == 25711271)))) else (if q < 25863259 then (if q < 25771531 then (q == 25729410) else (if q < 25789670 then (q == 25771531) else (q == 25789670))) else (if q < 25897710 then (if q < 25880008 then (q == 25863259) else (q == 25880008)) else (if q < 25945289 then (q == 25897710) else (q == 25945289))))))) else (if q < 26627543 then (if q < 26271264 then (if q < 26146800 then (if q < 25989136 then (if q < 25950374 then (q == 25947901) else (if q < 25964650 then (q == 25950374) else (q == 25964650))) else (if q < 26049396 then (if q < 26039327 then (q == 25989136) else (q == 26039327)) else (if q < 26099587 then (q == 26049396) else (q == 26099587)))) else (if q < 26180580 then (if q < 26163831 then (q == 26146800) else (if q < 26176362 then (q == 26163831) else (q == 26176362))) else (if q < 26193788 then (if q < 26193111 then (q == 26180580) else (q == 26193111)) else (if q < 26207060 then (q == 26193788) else (q == 26207060))))) else (if q < 26489806 then (if q < 26332142 then (if q < 26278430 then (q == 26271264) else (if q < 26328048 then (q == 26278430) else (q == 26328048))) else (if q < 26385519 then (if q < 26367380 then (q == 26332142) else (q == 26367380)) else (if q < 26475857 then (q == 26385519) else (q == 26475857)))) else (if q < 26537205 then (if q < 26494360 then (q == 26489806) else (if q < 26536117 then (q == 26494360) else (q == 26536117))) else (if q < 26610794 then (if q < 26601449 then (q == 26537205) else (q == 26601449)) else (if q < 26625454 then (q == 26610794) else (q == 26625454)))))) else (if q < 27019843 then (if q < 26802909 then (if q < 26712185 then (if q < 26645245 then (q == 26627543) else (if q < 26695436 then (q == 26645245) else (q == 26695436))) else (if q < 26776429 then (if q < 26737097 then (q == 26712185) else (q == 26737097)) else (if q < 26789763 then (q == 26776429) else (q == 26789763)))) else (if q < 26911366 then (if q < 26820335 then (q == 26802909) else (if q < 26836689 then (q == 26820335) else (q == 26836689))) else (if q < 26930727 then (if q < 26928115 then (q == 26911366) else (q == 26928115)) else (if q < 26954595 then (q == 26930727) else (q == 26954595))))) else (if q < 27237341 then (if q < 27080103 then (if q < 27046323 then (q == 27019843) else (if q < 27063072 then (q == 27046323) else (q == 27063072))) else (if q < 27219448 then (if q < 27159188 then (q == 27080103) else (q == 27159188)) else (if q < 27221303 then (q == 27219448) else (q == 27221303)))) else (if q < 27281563 then (if q < 27244507 then (q == 27237341) else (if q < 27261256 then (q == 27244507) else (q == 27261256))) else (if q < 27372989 then (if q < 27283652 then (q == 27281563) else (q == 27283652)) else (if q < 27393206 then (q == 27372989) else (q == 27393206)))))))))) else (if q < 34756133 then (if q < 30584923 then (if q < 29011924 then (if q < 28160102 then (if q < 27815297 then (if q < 27637842 then (if q < 27547504 then (if q < 27487244 then (q == 27445872) else (if q < 27502194 then (q == 27487244) else (q == 27502194))) else (if q < 27584224 then (q == 27547504) else (if q < 27586836 then (q == 27584224) else (q == 27586836)))) else (if q < 27692701 then (if q < 27675952 then (q == 27637842) else (if q < 27678262 then (q == 27675952) else (q == 27678262))) else (if q < 27738522 then (if q < 27719181 then (q == 27692701) else (q == 27719181)) else (if q < 27780059 then (q == 27738522) else (q == 27780059))))) else (if q < 27966983 then (if q < 27832723 then (if q < 27827638 then (q == 27815297) else (if q < 27830250 then (q == 27827638) else (q == 27830250))) else (if q < 27917365 then (if q < 27846999 then (q == 27832723) else (q == 27846999)) else (if q < 27955039 then (q == 27917365) else (q == 27955039)))) else (if q < 28075460 then (if q < 28029098 then (q == 27966983) else (if q < 28058711 then (q == 28029098) else (q == 28058711))) else (if q < 28106725 then (if q < 28089976 then (q == 28075460) else (q == 28089976)) else (if q < 28143353 then (q == 28106725) else (q == 28143353)))))) else (if q < 28527594 then (if q < 28295039 then (if q < 28247640 then (if q < 28160779 then (q == 28160102) else (if q < 28233691 then (q == 28160779) else (q == 28233691))) else (if q < 28264389 then (if q < 28249729 then (q == 28247640) else (q == 28249729)) else (if q < 28293951 then (q == 28264389) else (q == 28293951)))) else (if q < 28376032 then (if q < 28334371 then (q == 28295039) else (if q < 28359283 then (q == 28334371) else (q == 28359283))) else (if q < 28442848 then (if q < 28385377 then (q == 28376032) else (q == 28385377)) else (if q < 28503108 then (q == 28442848) else (q == 28503108))))) else (if q < 28719038 then (if q < 28594534 then (if q < 28577785 then (q == 28527594) else (if q < 28578169 then (q == 28577785) else (q == 28578169))) else (if q < 28685258 then (if q < 28658778 then (q == 28594534) else (q == 28658778)) else (if q < 28702574 then (q == 28685258) else (q == 28702574)))) else (if q < 28820906 then (if q < 28731569 then (q == 28719038) else (if q < 28762834 then (q == 28731569) else (q == 28762834))) else (if q < 28920498 then (if q < 28860238 then (q == 28820906) else (q == 28860238)) else (if q < 28995175 then (q == 28920498) else (q == 28995175))))))) else (if q < 29799714 then (if q < 29450535 then (if q < 29186439 then (if q < 29103652 then (if q < 29032141 then (q == 29011924) else (if q < 29041486 then (q == 29032141) else (q == 29041486))) else (if q < 29126179 then (q == 29103652) else (if q < 29163912 then (q == 29126179) else (q == 29163912)))) else (if q < 29275555 then (if q < 29250643 then (q == 29186439) else (if q < 29260028 then (q == 29250643) else (q == 29260028))) else (if q < 29314887 then (if q < 29276777 then (q == 29275555) else (q == 29276777)) else (if q < 29328221 then (q == 29314887) else (q == 29328221))))) else (if q < 29604833 then (if q < 29477015 then (if q < 29466573 then (q == 29450535) else (if q < 29469185 then (q == 29466573) else (q == 29469185))) else (if q < 29554642 then (if q < 29537893 then (q == 29477015) else (q == 29537893)) else (if q < 29590557 then (q == 29554642) else (q == 29590557)))) else (if q < 29728911 then (if q < 29668033 then (q == 29604833) else (if q < 29697646 then (q == 29668033) else (q == 29697646))) else (if q < 29776510 then (if q < 29759761 then (q == 29728911) else (q == 29759761)) else (if q < 29782288 then (q == 29776510) else (q == 29782288)))))) else (if q < 30176300 then (if q < 29971648 then (if q < 29872626 then (if q < 29833294 then (q == 29799714) else (if q < 29837388 then (q == 29833294) else (q == 29837388))) else (if q < 29932886 then (if q < 29911447 then (q == 29872626) else (q == 29911447)) else (if q < 29933974 then (q == 29932886) else (q == 29933974)))) else (if q < 30025702 then (if q < 30007563 then (q == 29971648) else (if q < 30024312 then (q == 30007563) else (q == 30024312))) else (if q < 30116040 then (if q < 30042451 then (q == 30025702) else (q == 30042451)) else (if q < 30150491 then (q == 30116040) else (q == 30150491))))) else (if q < 30352368 then (if q < 30216720 then (if q < 30200682 then (q == 30176300) else (if q < 30210751 then (q == 30200682) else (q == 30210751))) else (if q < 30285428 then (if q < 30260942 then (q == 30216720) else (q == 30260942)) else (if q < 30302177 then (q == 30285428) else (q == 30302177)))) else (if q < 30459841 then (if q < 30416612 then (q == 30352368) else (if q < 30443092 then (q == 30416612) else (q == 30443092))) else (if q < 30489403 then (if q < 30476872 then (q == 30459841) else (q == 30476872)) else (if q < 30493497 then (q == 30489403) else (q == 30493497)))))))) else (if q < 32560681 then (if q < 31550382 then (if q < 31072721 then (if q < 30772149 then (if q < 30680421 then (if q < 30627757 then (q == 30584923) else (if q < 30645183 then (q == 30627757) else (q == 30645183))) else (if q < 30698560 then (q == 30680421) else (if q < 30742587 then (q == 30698560) else (q == 30742587)))) else (if q < 30914490 then (if q < 30788898 then (q == 30772149) else (if q < 30802847 then (q == 30788898) else (q == 30802847))) else (if q < 30958286 then (if q < 30923835 then (q == 30914490) else (q == 30923835)) else (if q < 31008477 then (q == 30958286) else (q == 31008477))))) else (if q < 31243768 then (if q < 31176828 then (if q < 31089470 then (q == 31072721) else (if q < 31115950 then (q == 31089470) else (q == 31115950))) else (if q < 31227019 then (if q < 31224407 then (q == 31176828) else (q == 31224407)) else (if q < 31241032 then (q == 31227019) else (q == 31241032)))) else (if q < 31398696 then (if q < 31332884 then (q == 31243768) else (if q < 31359364 then (q == 31332884) else (q == 31359364))) else (if q < 31472229 then (if q < 31455480 then (q == 31398696) else (q == 31455480)) else (if q < 31534344 then (q == 31472229) else (q == 31534344)))))) else (if q < 32083031 then (if q < 31839617 then (if q < 31664637 then (if q < 31557548 then (q == 31550382) else (if q < 31595222 then (q == 31557548) else (q == 31595222))) else (if q < 31800285 then (if q < 31754975 then (q == 31664637) else (q == 31754975)) else (if q < 31815235 then (q == 31800285) else (q == 31815235)))) else (if q < 31974554 then (if q < 31899877 then (q == 31839617) else (if q < 31924363 then (q == 31899877) else (q == 31924363))) else (if q < 31991303 then (if q < 31988993 then (q == 31974554) else (q == 31988993)) else (if q < 32032840 then (q == 31991303) else (q == 32032840))))) else (if q < 32371752 then (if q < 32143291 then (if q < 32093100 then (q == 32083031) else (if q < 32128338 then (q == 32093100) else (q == 32128338))) else (if q < 32268080 then (if q < 32251331 then (q == 32143291) else (q == 32251331)) else (if q < 32342757 then (q == 32268080) else (q == 32342757)))) else (if q < 32456394 then (if q < 32403017 then (q == 32371752) else (if q < 32411084 then (q == 32403017) else (q == 32411084))) else (if q < 32510106 then (if q < 32500421 then (q == 32456394) else (q == 32500421)) else (if q < 32546732 then (q == 32510106) else (q == 32546732))))))) else (if q < 33790674 then (if q < 32998866 then (if q < 32739140 then (if q < 32672324 then (if q < 32562770 then (q == 32560681) else (if q < 32647412 then (q == 32562770) else (q == 32647412))) else (if q < 32685086 then (q == 32672324) else (if q < 32688949 then (q == 32685086) else (q == 32688949)))) else (if q < 32890826 then (if q < 32755889 then (q == 32739140) else (if q < 32840635 then (q == 32755889) else (q == 32840635))) else (if q < 32971819 then (if q < 32955070 then (q == 32890826) else (q == 32955070)) else (if q < 32998299 then (q == 32971819) else (q == 32998299))))) else (if q < 33422471 then (if q < 33173279 then (if q < 33015615 then (q == 32998866) else (if q < 33156530 then (q == 33015615) else (q == 33156530))) else (if q < 33308216 then (if q < 33234157 then (q == 33173279) else (q == 33234157)) else (if q < 33416693 then (q == 33308216) else (q == 33416693)))) else (if q < 33573069 then (if q < 33439220 then (q == 33422471) else (if q < 33512809 then (q == 33439220) else (q == 33512809))) else (if q < 33721966 then (if q < 33627928 then (q == 33573069) else (q == 33627928)) else (if q < 33782226 then (q == 33721966) else (q == 33782226)))))) else (if q < 34284689 then (if q < 34095329 then (if q < 33981692 then (if q < 33850934 then (q == 33790674) else (if q < 33890266 then (q == 33850934) else (q == 33890266))) else (if q < 34041952 then (if q < 34010687 then (q == 33981692) else (q == 34010687)) else (if q < 34072802 then (q == 34041952) else (q == 34072802)))) else (if q < 34150429 then (if q < 34133003 then (q == 34095329) else (if q < 34133680 then (q == 34133003) else (q == 34133680))) else (if q < 34185667 then (if q < 34168918 then (q == 34150429) else (q == 34168918)) else (if q < 34267940 then (q == 34185667) else (q == 34267940))))) else (if q < 34513723 then (if q < 34378075 then (if q < 34320604 then (q == 34284689) else (if q < 34338743 then (q == 34320604) else (q == 34338743))) else (if q < 34446783 then (if q < 34429081 then (q == 34378075) else (q == 34429081)) else (if q < 34463532 then (q == 34446783) else (q == 34463532)))) else (if q < 34598469 then (if q < 34529761 then (q == 34513723) else (if q < 34567435 then (q == 34529761) else (q == 34567435))) else (if q < 34729653 then (if q < 34637801 then (q == 34598469) else (q == 34637801)) else (if q < 34746278 then (q == 34729653) else (q == 34746278))))))))) else (if q < 40984502 then (if q < 37825850 then (if q < 36152658 then (if q < 35489869 then (if q < 35038879 then (if q < 34881215 then (if q < 34806538 then (q == 34756133) else (if q < 34880538 then (q == 34806538) else (q == 34880538))) else (if q < 34897964 then (q == 34881215) else (if q < 34940798 then (q == 34897964) else (q == 34940798)))) else (if q < 35223544 then (if q < 35055628 then (q == 35038879) else (if q < 35085190 then (q == 35055628) else (q == 35085190))) else (if q < 35429609 then (if q < 35385762 then (q == 35223544) else (q == 35385762)) else (if q < 35479800 then (q == 35429609) else (q == 35479800))))) else (if q < 35908263 then (if q < 35711737 then (if q < 35540060 then (q == 35489869) else (if q < 35554073 then (q == 35540060) else (q == 35554073))) else (if q < 35772615 then (if q < 35768521 then (q == 35711737) else (q == 35768521)) else (if q < 35906875 then (q == 35772615) else (q == 35906875)))) else (if q < 36051267 then (if q < 35977678 then (q == 35908263) else (if q < 36015352 then (q == 35977678) else (q == 36015352))) else (if q < 36085718 then (if q < 36068016 then (q == 36051267) else (q == 36068016)) else (if q < 36135909 then (q == 36085718) else (q == 36135909)))))) else (if q < 36813462 then (if q < 36504112 then (if q < 36325269 then (if q < 36237404 then (q == 36152658) else (if q < 36287595 then (q == 36237404) else (q == 36287595))) else (if q < 36345881 then (if q < 36329132 then (q == 36325269) else (q == 36329132)) else (if q < 36396072 then (q == 36345881) else (q == 36396072)))) else (if q < 36655798 then (if q < 36520150 then (q == 36504112) else (if q < 36564372 then (q == 36520150) else (q == 36564372))) else (if q < 36724125 then (if q < 36671461 then (q == 36655798) else (q == 36671461)) else (if q < 36762887 then (q == 36724125) else (q == 36762887))))) else (if q < 37311907 then (if q < 36998127 then (if q < 36823147 then (q == 36813462) else (if q < 36981378 then (q == 36823147) else (q == 36981378))) else (if q < 37052181 then (if q < 37001990 then (q == 36998127) else (q == 37001990)) else (if q < 37268111 then (q == 37052181) else (q == 37268111)))) else (if q < 37530449 then (if q < 37418996 then (q == 37311907) else (if q < 37469571 then (q == 37418996) else (q == 37469571))) else (if q < 37735512 then (if q < 37547198 then (q == 37530449) else (q == 37547198)) else (if q < 37773186 then (q == 37735512) else (q == 37773186))))))) else (if q < 39193579 then (if q < 38446721 then (if q < 38143047 then (if q < 38018258 then (if q < 37964204 then (q == 37825850) else (if q < 37968067 then (q == 37964204) else (q == 37968067))) else (if q < 38035007 then (q == 38018258) else (if q < 38103715 then (q == 38035007) else (q == 38103715)))) else (if q < 38294733 then (if q < 38203307 then (q == 38143047) else (if q < 38277984 then (q == 38203307) else (q == 38277984))) else (if q < 38429295 then (if q < 38386461 then (q == 38294733) else (q == 38386461)) else (if q < 38446044 then (q == 38429295) else (q == 38446044))))) else (if q < 38759824 then (if q < 38580981 then (if q < 38481959 then (q == 38446721) else (if q < 38520721 then (q == 38481959) else (q == 38520721))) else (if q < 38691116 then (if q < 38620313 then (q == 38580981) else (q == 38620313)) else (if q < 38728790 then (q == 38691116) else (q == 38728790)))) else (if q < 38950842 then (if q < 38863727 then (q == 38759824) else (if q < 38880476 then (q == 38863727) else (q == 38880476))) else (if q < 39059319 then (if q < 39042570 then (q == 38950842) else (q == 39042570)) else (if q < 39176830 then (q == 39059319) else (q == 39176830)))))) else (if q < 40311644 then (if q < 39742650 then (if q < 39412121 then (if q < 39194256 then (q == 39193579) else (if q < 39351920 then (q == 39194256) else (q == 39351920))) else (if q < 39536585 then (if q < 39476325 then (q == 39412121) else (q == 39476325)) else (if q < 39725901 then (q == 39536585) else (q == 39725901)))) else (if q < 40068230 then (if q < 39792841 then (q == 39742650) else (if q < 40025396 then (q == 39792841) else (q == 40025396))) else (if q < 40159656 then (if q < 40085656 then (q == 40068230) else (q == 40085656)) else (if q < 40219916 then (q == 40159656) else (q == 40219916))))) else (if q < 40638310 then (if q < 40398759 then (if q < 40328393 then (q == 40311644) else (if q < 40364308 then (q == 40328393) else (q == 40364308))) else (if q < 40486624 then (if q < 40448950 then (q == 40398759) else (q == 40448950)) else (if q < 40502662 then (q == 40486624) else (q == 40502662)))) else (if q < 40815765 then (if q < 40642173 then (q == 40638310) else (if q < 40681505 then (q == 40642173) else (q == 40681505))) else (if q < 40833191 then (if q < 40817153 then (q == 40815765) else (q == 40817153)) else (if q < 40924242 then (q == 40833191) else (q == 40924242)))))))) else (if q < 45411552 then (if q < 43041831 then (if q < 42281108 then (if q < 41783230 then (if q < 41234159 then (if q < 41059179 then (q == 40984502) else (if q < 41075928 then (q == 41059179) else (q == 41075928))) else (if q < 41294419 then (q == 41234159) else (if q < 41732037 then (q == 41294419) else (q == 41732037)))) else (if q < 42086227 then (if q < 41843490 then (q == 41783230) else (if q < 41950579 then (q == 41843490) else (q == 41950579))) else (if q < 42260496 then (if q < 42125559 then (q == 42086227) else (q == 42125559)) else (if q < 42277245 then (q == 42260496) else (q == 42277245))))) else (if q < 42698114 then (if q < 42439339 then (if q < 42331299 then (q == 42281108) else (if q < 42368973 then (q == 42331299) else (q == 42368973))) else (if q < 42591025 then (if q < 42456088 then (q == 42439339) else (q == 42456088)) else (if q < 42682076 then (q == 42591025) else (q == 42682076)))) else (if q < 42833762 then (if q < 42699502 then (q == 42698114) else (if q < 42742336 then (q == 42699502) else (q == 42742336))) else (if q < 42933354 then (if q < 42873094 then (q == 42833762) else (q == 42873094)) else (if q < 43025082 then (q == 42933354) else (q == 43025082)))))) else (if q < 44381271 then (if q < 43772617 then (if q < 43355611 then (if q < 43116508 then (q == 43041831) else (if q < 43176768 then (q == 43116508) else (q == 43176768))) else (if q < 43708413 then (if q < 43489871 then (q == 43355611) else (q == 43489871)) else (if q < 43725162 then (q == 43708413) else (q == 43725162)))) else (if q < 44038942 then (if q < 43789366 then (q == 43772617) else (if q < 44007908 then (q == 43789366) else (q == 44007908))) else (if q < 44321688 then (if q < 44321011 then (q == 44038942) else (q == 44321011)) else (if q < 44338437 then (q == 44321688) else (q == 44338437))))) else (if q < 44799665 then (if q < 44564425 then (if q < 44455948 then (q == 44381271) else (if q < 44472697 then (q == 44455948) else (q == 44472697))) else (if q < 44664017 then (if q < 44624685 then (q == 44564425) else (q == 44624685)) else (if q < 44755443 then (q == 44664017) else (q == 44755443)))) else (if q < 45128806 then (if q < 44815703 then (q == 44799665) else (if q < 44994546 then (q == 44815703) else (q == 44994546))) else (if q < 45237283 then (if q < 45220534 then (q == 45128806) else (q == 45220534)) else (if q < 45372220 then (q == 45237283) else (q == 45372220))))))) else (if q < 48768989 then (if q < 47011155 then (if q < 46438600 then (if q < 46096271 then (if q < 45547200 then (q == 45411552) else (if q < 45765742 then (q == 45547200) else (q == 45765742))) else (if q < 46263620 then (if q < 46203360 then (q == 46096271) else (q == 46203360)) else (if q < 46421851 then (q == 46263620) else (q == 46421851)))) else (if q < 46682014 then (if q < 46513277 then (q == 46438600) else (if q < 46573537 then (q == 46513277) else (q == 46573537))) else (if q < 46859469 then (if q < 46752380 then (q == 46682014) else (q == 46752380)) else (if q < 46995117 then (q == 46859469) else (q == 46995117))))) else (if q < 48021454 then (if q < 47277863 then (if q < 47169386 then (q == 47011155) else (if q < 47186135 then (q == 47169386) else (q == 47186135))) else (if q < 47429549 then (if q < 47338123 then (q == 47277863) else (q == 47338123)) else (if q < 47961194 then (q == 47429549) else (q == 47961194)))) else (if q < 48320949 then (if q < 48085658 then (q == 48021454) else (if q < 48304200 then (q == 48085658) else (q == 48304200))) else (if q < 48634052 then (if q < 48617303 then (q == 48320949) else (q == 48617303)) else (if q < 48634729 then (q == 48634052) else (q == 48634729)))))) else (if q < 51172510 then (if q < 49724593 then (if q < 48977058 then (if q < 48877466 then (q == 48768989) else (if q < 48916798 then (q == 48877466) else (q == 48916798))) else (if q < 49068484 then (if q < 49051735 then (q == 48977058) else (q == 49051735)) else (if q < 49533575 then (q == 49068484) else (q == 49533575)))) else (if q < 50516401 then (if q < 50078783 then (q == 49724593) else (if q < 50499652 then (q == 50078783) else (q == 50499652))) else (if q < 50734892 then (if q < 50674632 then (q == 50516401) else (q == 50674632)) else (if q < 50826318 then (q == 50734892) else (q == 50826318))))) else (if q < 53213090 then (if q < 52274235 then (if q < 51482427 then (q == 51172510) else (if q < 51590904 then (q == 51482427) else (q == 51590904))) else (if q < 52617241 then (if q < 52556981 then (q == 52274235) else (q == 52556981)) else (if q < 52930344 then (q == 52617241) else (q == 52930344)))) else (if q < 54812693 then (if q < 53229839 then (q == 53213090) else (if q < 53364776 then (q == 53229839) else (q == 53364776))) else (if q < 56870022 then (if q < 54987673 then (q == 54812693) else (q == 54987673)) else (if q < 57526131 then (q == 56870022) else (q == 57526131)))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4Chunk0 : scan (rejectedDemand queries 143113647 17070315 hit4) (upCost.drop 1) 4 60699362 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4Chunk1 : scan (rejectedDemand queries 143113647 17070315 hit4) (upCost.drop 1) 3 58217181 2482181 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 143113647 17070315 hit4) (upCost.drop 0) 4 60699362 0 = false := by
  change scan (rejectedDemand queries 143113647 17070315 hit4) (2482181 :: upCost.drop 1) 4 60699362 0 = false
  exact scan_reassemble (rejectedDemand queries 143113647 17070315 hit4) 2482181 (upCost.drop 1) 4 60699362 0
    (by decide) (by decide) up4Chunk0 up4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan (hit4) (downCost.drop 30) 3 57526131 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan (hit4) (downCost.drop 30) 2 43554250 13971881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan (hit4) (downCost.drop 29) 3 57526131 0 = false := by
  change scan (hit4) (13971881 :: downCost.drop 30) 3 57526131 0 = false
  exact scan_reassemble (hit4) 13971881 (downCost.drop 30) 3 57526131 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan (hit4) (downCost.drop 29) 2 43576169 13949962 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan (hit4) (downCost.drop 28) 3 57526131 0 = false := by
  change scan (hit4) (13949962 :: downCost.drop 29) 3 57526131 0 = false
  exact scan_reassemble (hit4) 13949962 (downCost.drop 29) 3 57526131 0
    (by decide) (by decide) down4Chunk2 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan (hit4) (downCost.drop 28) 2 43588613 13937518 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan (hit4) (downCost.drop 27) 3 57526131 0 = false := by
  change scan (hit4) (13937518 :: downCost.drop 28) 3 57526131 0 = false
  exact scan_reassemble (hit4) 13937518 (downCost.drop 28) 3 57526131 0
    (by decide) (by decide) down4Chunk4 down4Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan (hit4) (downCost.drop 27) 2 43632579 13893552 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan (hit4) (downCost.drop 26) 3 57526131 0 = false := by
  change scan (hit4) (13893552 :: downCost.drop 27) 3 57526131 0 = false
  exact scan_reassemble (hit4) 13893552 (downCost.drop 27) 3 57526131 0
    (by decide) (by decide) down4Chunk6 down4Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan (hit4) (downCost.drop 26) 2 43668030 13858101 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan (hit4) (downCost.drop 25) 3 57526131 0 = false := by
  change scan (hit4) (13858101 :: downCost.drop 26) 3 57526131 0 = false
  exact scan_reassemble (hit4) 13858101 (downCost.drop 26) 3 57526131 0
    (by decide) (by decide) down4Chunk8 down4Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan (hit4) (downCost.drop 25) 2 43731713 13794418 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan (hit4) (downCost.drop 24) 3 57526131 0 = false := by
  change scan (hit4) (13794418 :: downCost.drop 25) 3 57526131 0 = false
  exact scan_reassemble (hit4) 13794418 (downCost.drop 25) 3 57526131 0
    (by decide) (by decide) down4Chunk10 down4Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan (hit4) (downCost.drop 24) 2 43839159 13686972 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan (hit4) (downCost.drop 23) 3 57526131 0 = false := by
  change scan (hit4) (13686972 :: downCost.drop 24) 3 57526131 0 = false
  exact scan_reassemble (hit4) 13686972 (downCost.drop 24) 3 57526131 0
    (by decide) (by decide) down4Chunk12 down4Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan (hit4) (downCost.drop 23) 2 43903872 13622259 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan (hit4) (downCost.drop 22) 3 57526131 0 = false := by
  change scan (hit4) (13622259 :: downCost.drop 23) 3 57526131 0 = false
  exact scan_reassemble (hit4) 13622259 (downCost.drop 23) 3 57526131 0
    (by decide) (by decide) down4Chunk14 down4Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan (hit4) (downCost.drop 22) 2 43939249 13586882 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan (hit4) (downCost.drop 21) 3 57526131 0 = false := by
  change scan (hit4) (13586882 :: downCost.drop 22) 3 57526131 0 = false
  exact scan_reassemble (hit4) 13586882 (downCost.drop 22) 3 57526131 0
    (by decide) (by decide) down4Chunk16 down4Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan (hit4) (downCost.drop 21) 2 44016452 13509679 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan (hit4) (downCost.drop 20) 3 57526131 0 = false := by
  change scan (hit4) (13509679 :: downCost.drop 21) 3 57526131 0 = false
  exact scan_reassemble (hit4) 13509679 (downCost.drop 21) 3 57526131 0
    (by decide) (by decide) down4Chunk18 down4Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan (hit4) (downCost.drop 20) 2 44058446 13467685 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan (hit4) (downCost.drop 19) 3 57526131 0 = false := by
  change scan (hit4) (13467685 :: downCost.drop 20) 3 57526131 0 = false
  exact scan_reassemble (hit4) 13467685 (downCost.drop 20) 3 57526131 0
    (by decide) (by decide) down4Chunk20 down4Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan (hit4) (downCost.drop 19) 2 44149651 13376480 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan (hit4) (downCost.drop 18) 3 57526131 0 = false := by
  change scan (hit4) (13376480 :: downCost.drop 19) 3 57526131 0 = false
  exact scan_reassemble (hit4) 13376480 (downCost.drop 19) 3 57526131 0
    (by decide) (by decide) down4Chunk22 down4Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan (hit4) (downCost.drop 18) 2 44554223 12971908 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan (hit4) (downCost.drop 17) 3 57526131 0 = false := by
  change scan (hit4) (12971908 :: downCost.drop 18) 3 57526131 0 = false
  exact scan_reassemble (hit4) 12971908 (downCost.drop 18) 3 57526131 0
    (by decide) (by decide) down4Chunk24 down4Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan (hit4) (downCost.drop 17) 2 44697370 12828761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk28 : scan (hit4) (downCost.drop 16) 3 57526131 0 = false := by
  change scan (hit4) (12828761 :: downCost.drop 17) 3 57526131 0 = false
  exact scan_reassemble (hit4) 12828761 (downCost.drop 17) 3 57526131 0
    (by decide) (by decide) down4Chunk26 down4Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk29 : scan (hit4) (downCost.drop 16) 2 44938101 12588030 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk30 : scan (hit4) (downCost.drop 15) 3 57526131 0 = false := by
  change scan (hit4) (12588030 :: downCost.drop 16) 3 57526131 0 = false
  exact scan_reassemble (hit4) 12588030 (downCost.drop 16) 3 57526131 0
    (by decide) (by decide) down4Chunk28 down4Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk31 : scan (hit4) (downCost.drop 15) 2 45025708 12500423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk32 : scan (hit4) (downCost.drop 14) 3 57526131 0 = false := by
  change scan (hit4) (12500423 :: downCost.drop 15) 3 57526131 0 = false
  exact scan_reassemble (hit4) 12500423 (downCost.drop 15) 3 57526131 0
    (by decide) (by decide) down4Chunk30 down4Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk33 : scan (hit4) (downCost.drop 14) 2 45523972 12002159 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk34 : scan (hit4) (downCost.drop 13) 3 57526131 0 = false := by
  change scan (hit4) (12002159 :: downCost.drop 14) 3 57526131 0 = false
  exact scan_reassemble (hit4) 12002159 (downCost.drop 14) 3 57526131 0
    (by decide) (by decide) down4Chunk32 down4Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk35 : scan (hit4) (downCost.drop 13) 2 45636477 11889654 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk36 : scan (hit4) (downCost.drop 12) 3 57526131 0 = false := by
  change scan (hit4) (11889654 :: downCost.drop 13) 3 57526131 0 = false
  exact scan_reassemble (hit4) 11889654 (downCost.drop 13) 3 57526131 0
    (by decide) (by decide) down4Chunk34 down4Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk37 : scan (hit4) (downCost.drop 12) 2 46001842 11524289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk38 : scan (hit4) (downCost.drop 11) 3 57526131 0 = false := by
  change scan (hit4) (11524289 :: downCost.drop 12) 3 57526131 0 = false
  exact scan_reassemble (hit4) 11524289 (downCost.drop 12) 3 57526131 0
    (by decide) (by decide) down4Chunk36 down4Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk39 : scan (hit4) (downCost.drop 11) 2 46411586 11114545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk40 : scan (hit4) (downCost.drop 10) 3 57526131 0 = false := by
  change scan (hit4) (11114545 :: downCost.drop 11) 3 57526131 0 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 11) 3 57526131 0
    (by decide) (by decide) down4Chunk38 down4Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk41 : scan (hit4) (downCost.drop 11) 2 46711105 10815026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk42 : scan (hit4) (downCost.drop 11) 1 35596560 21929571 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk43 : scan (hit4) (downCost.drop 10) 2 46711105 10815026 = false := by
  change scan (hit4) (11114545 :: downCost.drop 11) 2 46711105 10815026 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 11) 2 46711105 10815026
    (by decide) (by decide) down4Chunk41 down4Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk44 : scan (hit4) (downCost.drop 9) 3 57526131 0 = false := by
  change scan (hit4) (10815026 :: downCost.drop 10) 3 57526131 0 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 10) 3 57526131 0
    (by decide) (by decide) down4Chunk40 down4Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk45 : scan (hit4) (downCost.drop 11) 2 47202558 10323573 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk46 : scan (hit4) (downCost.drop 11) 1 36088013 21438118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk47 : scan (hit4) (downCost.drop 10) 2 47202558 10323573 = false := by
  change scan (hit4) (11114545 :: downCost.drop 11) 2 47202558 10323573 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 11) 2 47202558 10323573
    (by decide) (by decide) down4Chunk45 down4Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk48 : scan (hit4) (downCost.drop 10) 1 36387532 21138599 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk49 : scan (hit4) (downCost.drop 9) 2 47202558 10323573 = false := by
  change scan (hit4) (10815026 :: downCost.drop 10) 2 47202558 10323573 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 10) 2 47202558 10323573
    (by decide) (by decide) down4Chunk47 down4Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk50 : scan (hit4) (downCost.drop 8) 3 57526131 0 = false := by
  change scan (hit4) (10323573 :: downCost.drop 9) 3 57526131 0 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 9) 3 57526131 0
    (by decide) (by decide) down4Chunk44 down4Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk51 : scan (hit4) (downCost.drop 11) 2 47747894 9778237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk52 : scan (hit4) (downCost.drop 11) 1 36633349 20892782 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk53 : scan (hit4) (downCost.drop 10) 2 47747894 9778237 = false := by
  change scan (hit4) (11114545 :: downCost.drop 11) 2 47747894 9778237 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 11) 2 47747894 9778237
    (by decide) (by decide) down4Chunk51 down4Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk54 : scan (hit4) (downCost.drop 10) 1 36932868 20593263 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk55 : scan (hit4) (downCost.drop 9) 2 47747894 9778237 = false := by
  change scan (hit4) (10815026 :: downCost.drop 10) 2 47747894 9778237 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 10) 2 47747894 9778237
    (by decide) (by decide) down4Chunk53 down4Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk56 : scan (hit4) (downCost.drop 9) 1 37424321 20101810 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk57 : scan (hit4) (downCost.drop 8) 2 47747894 9778237 = false := by
  change scan (hit4) (10323573 :: downCost.drop 9) 2 47747894 9778237 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 9) 2 47747894 9778237
    (by decide) (by decide) down4Chunk55 down4Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk58 : scan (hit4) (downCost.drop 7) 3 57526131 0 = false := by
  change scan (hit4) (9778237 :: downCost.drop 8) 3 57526131 0 = false
  exact scan_reassemble (hit4) 9778237 (downCost.drop 8) 3 57526131 0
    (by decide) (by decide) down4Chunk50 down4Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk59 : scan (hit4) (downCost.drop 11) 2 47942300 9583831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk60 : scan (hit4) (downCost.drop 11) 1 36827755 20698376 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk61 : scan (hit4) (downCost.drop 10) 2 47942300 9583831 = false := by
  change scan (hit4) (11114545 :: downCost.drop 11) 2 47942300 9583831 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 11) 2 47942300 9583831
    (by decide) (by decide) down4Chunk59 down4Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk62 : scan (hit4) (downCost.drop 10) 1 37127274 20398857 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk63 : scan (hit4) (downCost.drop 9) 2 47942300 9583831 = false := by
  change scan (hit4) (10815026 :: downCost.drop 10) 2 47942300 9583831 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 10) 2 47942300 9583831
    (by decide) (by decide) down4Chunk61 down4Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk64 : scan (hit4) (downCost.drop 9) 1 37618727 19907404 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk65 : scan (hit4) (downCost.drop 8) 2 47942300 9583831 = false := by
  change scan (hit4) (10323573 :: downCost.drop 9) 2 47942300 9583831 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 9) 2 47942300 9583831
    (by decide) (by decide) down4Chunk63 down4Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk66 : scan (hit4) (downCost.drop 8) 1 38164063 19362068 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk67 : scan (hit4) (downCost.drop 7) 2 47942300 9583831 = false := by
  change scan (hit4) (9778237 :: downCost.drop 8) 2 47942300 9583831 = false
  exact scan_reassemble (hit4) 9778237 (downCost.drop 8) 2 47942300 9583831
    (by decide) (by decide) down4Chunk65 down4Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk68 : scan (hit4) (downCost.drop 6) 3 57526131 0 = false := by
  change scan (hit4) (9583831 :: downCost.drop 7) 3 57526131 0 = false
  exact scan_reassemble (hit4) 9583831 (downCost.drop 7) 3 57526131 0
    (by decide) (by decide) down4Chunk58 down4Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk69 : scan (hit4) (downCost.drop 11) 2 49015551 8510580 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk70 : scan (hit4) (downCost.drop 11) 1 37901006 19625125 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk71 : scan (hit4) (downCost.drop 10) 2 49015551 8510580 = false := by
  change scan (hit4) (11114545 :: downCost.drop 11) 2 49015551 8510580 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 11) 2 49015551 8510580
    (by decide) (by decide) down4Chunk69 down4Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk72 : scan (hit4) (downCost.drop 10) 1 38200525 19325606 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk73 : scan (hit4) (downCost.drop 9) 2 49015551 8510580 = false := by
  change scan (hit4) (10815026 :: downCost.drop 10) 2 49015551 8510580 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 10) 2 49015551 8510580
    (by decide) (by decide) down4Chunk71 down4Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk74 : scan (hit4) (downCost.drop 9) 1 38691978 18834153 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk75 : scan (hit4) (downCost.drop 8) 2 49015551 8510580 = false := by
  change scan (hit4) (10323573 :: downCost.drop 9) 2 49015551 8510580 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 9) 2 49015551 8510580
    (by decide) (by decide) down4Chunk73 down4Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk76 : scan (hit4) (downCost.drop 8) 1 39237314 18288817 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk77 : scan (hit4) (downCost.drop 7) 2 49015551 8510580 = false := by
  change scan (hit4) (9778237 :: downCost.drop 8) 2 49015551 8510580 = false
  exact scan_reassemble (hit4) 9778237 (downCost.drop 8) 2 49015551 8510580
    (by decide) (by decide) down4Chunk75 down4Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk78 : scan (hit4) (downCost.drop 7) 1 39431720 18094411 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk79 : scan (hit4) (downCost.drop 6) 2 49015551 8510580 = false := by
  change scan (hit4) (9583831 :: downCost.drop 7) 2 49015551 8510580 = false
  exact scan_reassemble (hit4) 9583831 (downCost.drop 7) 2 49015551 8510580
    (by decide) (by decide) down4Chunk77 down4Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk80 : scan (hit4) (downCost.drop 5) 3 57526131 0 = false := by
  change scan (hit4) (8510580 :: downCost.drop 6) 3 57526131 0 = false
  exact scan_reassemble (hit4) 8510580 (downCost.drop 6) 3 57526131 0
    (by decide) (by decide) down4Chunk68 down4Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk81 : scan (hit4) (downCost.drop 11) 2 49251487 8274644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk82 : scan (hit4) (downCost.drop 11) 1 38136942 19389189 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk83 : scan (hit4) (downCost.drop 10) 2 49251487 8274644 = false := by
  change scan (hit4) (11114545 :: downCost.drop 11) 2 49251487 8274644 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 11) 2 49251487 8274644
    (by decide) (by decide) down4Chunk81 down4Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk84 : scan (hit4) (downCost.drop 10) 1 38436461 19089670 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk85 : scan (hit4) (downCost.drop 9) 2 49251487 8274644 = false := by
  change scan (hit4) (10815026 :: downCost.drop 10) 2 49251487 8274644 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 10) 2 49251487 8274644
    (by decide) (by decide) down4Chunk83 down4Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk86 : scan (hit4) (downCost.drop 9) 1 38927914 18598217 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk87 : scan (hit4) (downCost.drop 8) 2 49251487 8274644 = false := by
  change scan (hit4) (10323573 :: downCost.drop 9) 2 49251487 8274644 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 9) 2 49251487 8274644
    (by decide) (by decide) down4Chunk85 down4Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk88 : scan (hit4) (downCost.drop 8) 1 39473250 18052881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk89 : scan (hit4) (downCost.drop 7) 2 49251487 8274644 = false := by
  change scan (hit4) (9778237 :: downCost.drop 8) 2 49251487 8274644 = false
  exact scan_reassemble (hit4) 9778237 (downCost.drop 8) 2 49251487 8274644
    (by decide) (by decide) down4Chunk87 down4Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk90 : scan (hit4) (downCost.drop 7) 1 39667656 17858475 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk91 : scan (hit4) (downCost.drop 6) 2 49251487 8274644 = false := by
  change scan (hit4) (9583831 :: downCost.drop 7) 2 49251487 8274644 = false
  exact scan_reassemble (hit4) 9583831 (downCost.drop 7) 2 49251487 8274644
    (by decide) (by decide) down4Chunk89 down4Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk92 : scan (hit4) (downCost.drop 6) 1 40740907 16785224 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk93 : scan (hit4) (downCost.drop 5) 2 49251487 8274644 = false := by
  change scan (hit4) (8510580 :: downCost.drop 6) 2 49251487 8274644 = false
  exact scan_reassemble (hit4) 8510580 (downCost.drop 6) 2 49251487 8274644
    (by decide) (by decide) down4Chunk91 down4Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk94 : scan (hit4) (downCost.drop 4) 3 57526131 0 = false := by
  change scan (hit4) (8274644 :: downCost.drop 5) 3 57526131 0 = false
  exact scan_reassemble (hit4) 8274644 (downCost.drop 5) 3 57526131 0
    (by decide) (by decide) down4Chunk80 down4Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk95 : scan (hit4) (downCost.drop 11) 2 49745864 7780267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk96 : scan (hit4) (downCost.drop 11) 1 38631319 18894812 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk97 : scan (hit4) (downCost.drop 10) 2 49745864 7780267 = false := by
  change scan (hit4) (11114545 :: downCost.drop 11) 2 49745864 7780267 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 11) 2 49745864 7780267
    (by decide) (by decide) down4Chunk95 down4Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk98 : scan (hit4) (downCost.drop 10) 1 38930838 18595293 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk99 : scan (hit4) (downCost.drop 9) 2 49745864 7780267 = false := by
  change scan (hit4) (10815026 :: downCost.drop 10) 2 49745864 7780267 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 10) 2 49745864 7780267
    (by decide) (by decide) down4Chunk97 down4Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk100 : scan (hit4) (downCost.drop 9) 1 39422291 18103840 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk101 : scan (hit4) (downCost.drop 8) 2 49745864 7780267 = false := by
  change scan (hit4) (10323573 :: downCost.drop 9) 2 49745864 7780267 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 9) 2 49745864 7780267
    (by decide) (by decide) down4Chunk99 down4Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk102 : scan (hit4) (downCost.drop 8) 1 39967627 17558504 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk103 : scan (hit4) (downCost.drop 7) 2 49745864 7780267 = false := by
  change scan (hit4) (9778237 :: downCost.drop 8) 2 49745864 7780267 = false
  exact scan_reassemble (hit4) 9778237 (downCost.drop 8) 2 49745864 7780267
    (by decide) (by decide) down4Chunk101 down4Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk104 : scan (hit4) (downCost.drop 7) 1 40162033 17364098 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk105 : scan (hit4) (downCost.drop 6) 2 49745864 7780267 = false := by
  change scan (hit4) (9583831 :: downCost.drop 7) 2 49745864 7780267 = false
  exact scan_reassemble (hit4) 9583831 (downCost.drop 7) 2 49745864 7780267
    (by decide) (by decide) down4Chunk103 down4Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk106 : scan (hit4) (downCost.drop 6) 1 41235284 16290847 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk107 : scan (hit4) (downCost.drop 5) 2 49745864 7780267 = false := by
  change scan (hit4) (8510580 :: downCost.drop 6) 2 49745864 7780267 = false
  exact scan_reassemble (hit4) 8510580 (downCost.drop 6) 2 49745864 7780267
    (by decide) (by decide) down4Chunk105 down4Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk108 : scan (hit4) (downCost.drop 5) 1 41471220 16054911 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk109 : scan (hit4) (downCost.drop 4) 2 49745864 7780267 = false := by
  change scan (hit4) (8274644 :: downCost.drop 5) 2 49745864 7780267 = false
  exact scan_reassemble (hit4) 8274644 (downCost.drop 5) 2 49745864 7780267
    (by decide) (by decide) down4Chunk107 down4Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk110 : scan (hit4) (downCost.drop 3) 3 57526131 0 = false := by
  change scan (hit4) (7780267 :: downCost.drop 4) 3 57526131 0 = false
  exact scan_reassemble (hit4) 7780267 (downCost.drop 4) 3 57526131 0
    (by decide) (by decide) down4Chunk94 down4Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk111 : scan (hit4) (downCost.drop 11) 2 50004617 7521514 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk112 : scan (hit4) (downCost.drop 11) 1 38890072 18636059 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk113 : scan (hit4) (downCost.drop 10) 2 50004617 7521514 = false := by
  change scan (hit4) (11114545 :: downCost.drop 11) 2 50004617 7521514 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 11) 2 50004617 7521514
    (by decide) (by decide) down4Chunk111 down4Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk114 : scan (hit4) (downCost.drop 10) 1 39189591 18336540 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk115 : scan (hit4) (downCost.drop 9) 2 50004617 7521514 = false := by
  change scan (hit4) (10815026 :: downCost.drop 10) 2 50004617 7521514 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 10) 2 50004617 7521514
    (by decide) (by decide) down4Chunk113 down4Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk116 : scan (hit4) (downCost.drop 9) 1 39681044 17845087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk117 : scan (hit4) (downCost.drop 8) 2 50004617 7521514 = false := by
  change scan (hit4) (10323573 :: downCost.drop 9) 2 50004617 7521514 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 9) 2 50004617 7521514
    (by decide) (by decide) down4Chunk115 down4Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk118 : scan (hit4) (downCost.drop 8) 1 40226380 17299751 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk119 : scan (hit4) (downCost.drop 7) 2 50004617 7521514 = false := by
  change scan (hit4) (9778237 :: downCost.drop 8) 2 50004617 7521514 = false
  exact scan_reassemble (hit4) 9778237 (downCost.drop 8) 2 50004617 7521514
    (by decide) (by decide) down4Chunk117 down4Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk120 : scan (hit4) (downCost.drop 7) 1 40420786 17105345 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk121 : scan (hit4) (downCost.drop 6) 2 50004617 7521514 = false := by
  change scan (hit4) (9583831 :: downCost.drop 7) 2 50004617 7521514 = false
  exact scan_reassemble (hit4) 9583831 (downCost.drop 7) 2 50004617 7521514
    (by decide) (by decide) down4Chunk119 down4Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk122 : scan (hit4) (downCost.drop 6) 1 41494037 16032094 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk123 : scan (hit4) (downCost.drop 5) 2 50004617 7521514 = false := by
  change scan (hit4) (8510580 :: downCost.drop 6) 2 50004617 7521514 = false
  exact scan_reassemble (hit4) 8510580 (downCost.drop 6) 2 50004617 7521514
    (by decide) (by decide) down4Chunk121 down4Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk124 : scan (hit4) (downCost.drop 5) 1 41729973 15796158 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk125 : scan (hit4) (downCost.drop 4) 2 50004617 7521514 = false := by
  change scan (hit4) (8274644 :: downCost.drop 5) 2 50004617 7521514 = false
  exact scan_reassemble (hit4) 8274644 (downCost.drop 5) 2 50004617 7521514
    (by decide) (by decide) down4Chunk123 down4Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk126 : scan (hit4) (downCost.drop 4) 1 42224350 15301781 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk127 : scan (hit4) (downCost.drop 3) 2 50004617 7521514 = false := by
  change scan (hit4) (7780267 :: downCost.drop 4) 2 50004617 7521514 = false
  exact scan_reassemble (hit4) 7780267 (downCost.drop 4) 2 50004617 7521514
    (by decide) (by decide) down4Chunk125 down4Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk128 : scan (hit4) (downCost.drop 2) 3 57526131 0 = false := by
  change scan (hit4) (7521514 :: downCost.drop 3) 3 57526131 0 = false
  exact scan_reassemble (hit4) 7521514 (downCost.drop 3) 3 57526131 0
    (by decide) (by decide) down4Chunk110 down4Chunk127

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk129 : scan (hit4) (downCost.drop 11) 2 51729118 5797013 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk130 : scan (hit4) (downCost.drop 11) 1 40614573 16911558 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk131 : scan (hit4) (downCost.drop 10) 2 51729118 5797013 = false := by
  change scan (hit4) (11114545 :: downCost.drop 11) 2 51729118 5797013 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 11) 2 51729118 5797013
    (by decide) (by decide) down4Chunk129 down4Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk132 : scan (hit4) (downCost.drop 10) 1 40914092 16612039 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk133 : scan (hit4) (downCost.drop 9) 2 51729118 5797013 = false := by
  change scan (hit4) (10815026 :: downCost.drop 10) 2 51729118 5797013 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 10) 2 51729118 5797013
    (by decide) (by decide) down4Chunk131 down4Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk134 : scan (hit4) (downCost.drop 9) 1 41405545 16120586 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk135 : scan (hit4) (downCost.drop 8) 2 51729118 5797013 = false := by
  change scan (hit4) (10323573 :: downCost.drop 9) 2 51729118 5797013 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 9) 2 51729118 5797013
    (by decide) (by decide) down4Chunk133 down4Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk136 : scan (hit4) (downCost.drop 8) 1 41950881 15575250 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk137 : scan (hit4) (downCost.drop 7) 2 51729118 5797013 = false := by
  change scan (hit4) (9778237 :: downCost.drop 8) 2 51729118 5797013 = false
  exact scan_reassemble (hit4) 9778237 (downCost.drop 8) 2 51729118 5797013
    (by decide) (by decide) down4Chunk135 down4Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk138 : scan (hit4) (downCost.drop 7) 1 42145287 15380844 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk139 : scan (hit4) (downCost.drop 6) 2 51729118 5797013 = false := by
  change scan (hit4) (9583831 :: downCost.drop 7) 2 51729118 5797013 = false
  exact scan_reassemble (hit4) 9583831 (downCost.drop 7) 2 51729118 5797013
    (by decide) (by decide) down4Chunk137 down4Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk140 : scan (hit4) (downCost.drop 6) 1 43218538 14307593 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk141 : scan (hit4) (downCost.drop 5) 2 51729118 5797013 = false := by
  change scan (hit4) (8510580 :: downCost.drop 6) 2 51729118 5797013 = false
  exact scan_reassemble (hit4) 8510580 (downCost.drop 6) 2 51729118 5797013
    (by decide) (by decide) down4Chunk139 down4Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk142 : scan (hit4) (downCost.drop 5) 1 43454474 14071657 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk143 : scan (hit4) (downCost.drop 4) 2 51729118 5797013 = false := by
  change scan (hit4) (8274644 :: downCost.drop 5) 2 51729118 5797013 = false
  exact scan_reassemble (hit4) 8274644 (downCost.drop 5) 2 51729118 5797013
    (by decide) (by decide) down4Chunk141 down4Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk144 : scan (hit4) (downCost.drop 4) 1 43948851 13577280 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk145 : scan (hit4) (downCost.drop 3) 2 51729118 5797013 = false := by
  change scan (hit4) (7780267 :: downCost.drop 4) 2 51729118 5797013 = false
  exact scan_reassemble (hit4) 7780267 (downCost.drop 4) 2 51729118 5797013
    (by decide) (by decide) down4Chunk143 down4Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk146 : scan (hit4) (downCost.drop 3) 1 44207604 13318527 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk147 : scan (hit4) (downCost.drop 2) 2 51729118 5797013 = false := by
  change scan (hit4) (7521514 :: downCost.drop 3) 2 51729118 5797013 = false
  exact scan_reassemble (hit4) 7521514 (downCost.drop 3) 2 51729118 5797013
    (by decide) (by decide) down4Chunk145 down4Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk148 : scan (hit4) (downCost.drop 1) 3 57526131 0 = false := by
  change scan (hit4) (5797013 :: downCost.drop 2) 3 57526131 0 = false
  exact scan_reassemble (hit4) 5797013 (downCost.drop 2) 3 57526131 0
    (by decide) (by decide) down4Chunk128 down4Chunk147

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk149 : scan (hit4) (downCost.drop 11) 2 53774343 3751788 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk150 : scan (hit4) (downCost.drop 11) 1 42659798 14866333 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk151 : scan (hit4) (downCost.drop 10) 2 53774343 3751788 = false := by
  change scan (hit4) (11114545 :: downCost.drop 11) 2 53774343 3751788 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 11) 2 53774343 3751788
    (by decide) (by decide) down4Chunk149 down4Chunk150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk152 : scan (hit4) (downCost.drop 10) 1 42959317 14566814 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk153 : scan (hit4) (downCost.drop 9) 2 53774343 3751788 = false := by
  change scan (hit4) (10815026 :: downCost.drop 10) 2 53774343 3751788 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 10) 2 53774343 3751788
    (by decide) (by decide) down4Chunk151 down4Chunk152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk154 : scan (hit4) (downCost.drop 9) 1 43450770 14075361 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk155 : scan (hit4) (downCost.drop 8) 2 53774343 3751788 = false := by
  change scan (hit4) (10323573 :: downCost.drop 9) 2 53774343 3751788 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 9) 2 53774343 3751788
    (by decide) (by decide) down4Chunk153 down4Chunk154

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk156 : scan (hit4) (downCost.drop 8) 1 43996106 13530025 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk157 : scan (hit4) (downCost.drop 7) 2 53774343 3751788 = false := by
  change scan (hit4) (9778237 :: downCost.drop 8) 2 53774343 3751788 = false
  exact scan_reassemble (hit4) 9778237 (downCost.drop 8) 2 53774343 3751788
    (by decide) (by decide) down4Chunk155 down4Chunk156

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk158 : scan (hit4) (downCost.drop 7) 1 44190512 13335619 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk159 : scan (hit4) (downCost.drop 6) 2 53774343 3751788 = false := by
  change scan (hit4) (9583831 :: downCost.drop 7) 2 53774343 3751788 = false
  exact scan_reassemble (hit4) 9583831 (downCost.drop 7) 2 53774343 3751788
    (by decide) (by decide) down4Chunk157 down4Chunk158

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk160 : scan (hit4) (downCost.drop 6) 1 45263763 12262368 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk161 : scan (hit4) (downCost.drop 5) 2 53774343 3751788 = false := by
  change scan (hit4) (8510580 :: downCost.drop 6) 2 53774343 3751788 = false
  exact scan_reassemble (hit4) 8510580 (downCost.drop 6) 2 53774343 3751788
    (by decide) (by decide) down4Chunk159 down4Chunk160

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk162 : scan (hit4) (downCost.drop 5) 1 45499699 12026432 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk163 : scan (hit4) (downCost.drop 4) 2 53774343 3751788 = false := by
  change scan (hit4) (8274644 :: downCost.drop 5) 2 53774343 3751788 = false
  exact scan_reassemble (hit4) 8274644 (downCost.drop 5) 2 53774343 3751788
    (by decide) (by decide) down4Chunk161 down4Chunk162

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk164 : scan (hit4) (downCost.drop 4) 1 45994076 11532055 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk165 : scan (hit4) (downCost.drop 3) 2 53774343 3751788 = false := by
  change scan (hit4) (7780267 :: downCost.drop 4) 2 53774343 3751788 = false
  exact scan_reassemble (hit4) 7780267 (downCost.drop 4) 2 53774343 3751788
    (by decide) (by decide) down4Chunk163 down4Chunk164

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk166 : scan (hit4) (downCost.drop 3) 1 46252829 11273302 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk167 : scan (hit4) (downCost.drop 2) 2 53774343 3751788 = false := by
  change scan (hit4) (7521514 :: downCost.drop 3) 2 53774343 3751788 = false
  exact scan_reassemble (hit4) 7521514 (downCost.drop 3) 2 53774343 3751788
    (by decide) (by decide) down4Chunk165 down4Chunk166

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk168 : scan (hit4) (downCost.drop 2) 1 47977330 9548801 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk169 : scan (hit4) (downCost.drop 1) 2 53774343 3751788 = false := by
  change scan (hit4) (5797013 :: downCost.drop 2) 2 53774343 3751788 = false
  exact scan_reassemble (hit4) 5797013 (downCost.drop 2) 2 53774343 3751788
    (by decide) (by decide) down4Chunk167 down4Chunk168

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan (hit4) (downCost.drop 0) 3 57526131 0 = false := by
  change scan (hit4) (3751788 :: downCost.drop 1) 3 57526131 0 = false
  exact scan_reassemble (hit4) 3751788 (downCost.drop 1) 3 57526131 0
    (by decide) (by decide) down4Chunk148 down4Chunk169

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 143113647 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 143113647 77769677 3 4 17070315 20243546 downCost upCost queries hit4 downOrder upOrder qBound
  · exact floor ([3751788,5797013,7521514] : List ℕ).toFinset downCost.toFinset 3 7521514 17070315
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1.H2 := SparseExchangePoints.answer
