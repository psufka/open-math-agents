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
private theorem qBound : ∀ q ∈ queries, q ≤ 144889093+75994231 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 23572623 then (if q < 19893108 then (if q < 18395000 then (if q < 17682703 then (if q < 17393982 then (if q < 17219002 then (if q < 17104747 then (if q < 17088709 then (if q < 17078038 then (q == 17074049) else (q == 17078038)) else (if q < 17090798 then (q == 17088709) else (q == 17090798))) else (if q < 17200352 then (if q < 17111913 then (q == 17104747) else (q == 17111913)) else (if q < 17216390 then (q == 17200352) else (q == 17216390)))) else (if q < 17340374 then (if q < 17283590 then (if q < 17253018 then (q == 17219002) else (q == 17253018)) else (if q < 17309340 then (q == 17283590) else (q == 17309340))) else (if q < 17374621 then (if q < 17354650 then (q == 17340374) else (q == 17354650)) else (if q < 17391370 then (q == 17374621) else (q == 17391370))))) else (if q < 17545668 then (if q < 17509578 then (if q < 17478728 then (if q < 17417850 then (q == 17393982) else (q == 17417850)) else (if q < 17483098 then (q == 17478728) else (q == 17483098))) else (if q < 17528919 then (if q < 17526327 then (q == 17509578) else (q == 17526327)) else (if q < 17543358 then (q == 17528919) else (q == 17543358)))) else (if q < 17623120 then (if q < 17587205 then (if q < 17549531 then (q == 17545668) else (q == 17549531)) else (if q < 17622443 then (q == 17587205) else (q == 17622443))) else (if q < 17637396 then (if q < 17634784 then (q == 17623120) else (q == 17634784)) else (if q < 17639869 then (q == 17637396) else (if q < 17661264 then (q == 17639869) else (q == 17661264))))))) else (if q < 18054786 then (if q < 17865857 then (if q < 17757380 then (if q < 17707762 then (if q < 17700596 then (q == 17682703) else (q == 17700596)) else (if q < 17724511 then (q == 17707762) else (q == 17724511))) else (if q < 17836244 then (if q < 17774129 then (q == 17757380) else (q == 17774129)) else (if q < 17859448 then (q == 17836244) else (q == 17859448)))) else (if q < 17965449 then (if q < 17926117 then (if q < 17897122 then (q == 17865857) else (q == 17897122)) else (if q < 17950499 then (q == 17926117) else (q == 17950499))) else (if q < 17967925 then (if q < 17966537 then (q == 17965449) else (q == 17966537)) else (if q < 18010759 then (q == 17967925) else (q == 18010759))))) else (if q < 18226689 then (if q < 18117135 then (if q < 18101097 then (if q < 18056875 then (q == 18054786) else (q == 18056875)) else (if q < 18102185 then (q == 18101097) else (q == 18102185))) else (if q < 18166429 then (if q < 18141517 then (q == 18117135) else (q == 18141517)) else (if q < 18201777 then (q == 18166429) else (q == 18201777)))) else (if q < 18295978 then (if q < 18290893 then (if q < 18243314 then (q == 18226689) else (q == 18243314)) else (if q < 18293505 then (q == 18290893) else (q == 18293505))) else (if q < 18334740 then (if q < 18310254 then (q == 18295978) else (q == 18310254)) else (if q < 18384931 then (q == 18334740) else (if q < 18385315 then (q == 18384931) else (q == 18385315)))))))) else (if q < 19122033 then (if q < 18758294 then (if q < 18552664 then (if q < 18509435 then (if q < 18445191 then (if q < 18430238 then (q == 18395000) else (q == 18430238)) else (if q < 18492404 then (q == 18445191) else (q == 18492404))) else (if q < 18526184 then (if q < 18521966 then (q == 18509435) else (q == 18521966)) else (if q < 18538715 then (q == 18526184) else (q == 18538715)))) else (if q < 18673652 then (if q < 18569980 then (if q < 18553231 then (q == 18552664) else (q == 18553231)) else (if q < 18624034 then (q == 18569980) else (q == 18624034))) else (if q < 18712984 then (if q < 18710895 then (q == 18673652) else (q == 18710895)) else (if q < 18727644 then (q == 18712984) else (q == 18727644))))) else (if q < 18974224 then (if q < 18839964 then (if q < 18822538 then (if q < 18802321 then (q == 18758294) else (q == 18802321)) else (if q < 18839287 then (q == 18822538) else (q == 18839287))) else (if q < 18862581 then (if q < 18848632 then (q == 18839964) else (q == 18848632)) else (if q < 18971058 then (q == 18862581) else (q == 18971058)))) else (if q < 19041040 then (if q < 18990849 then (if q < 18976836 then (q == 18974224) else (q == 18976836)) else (if q < 18993585 then (q == 18990849) else (q == 18993585))) else (if q < 19057789 then (if q < 19041424 then (q == 19041040) else (q == 19041424)) else (if q < 19067174 then (q == 19057789) else (if q < 19082701 then (q == 19067174) else (q == 19082701))))))) else (if q < 19565052 then (if q < 19300199 then (if q < 19256970 then (if q < 19148513 then (if q < 19135367 then (q == 19122033) else (q == 19135367)) else (if q < 19182293 then (q == 19148513) else (q == 19182293))) else (if q < 19276331 then (if q < 19273719 then (q == 19256970) else (q == 19273719)) else (if q < 19284161 then (q == 19276331) else (q == 19284161)))) else (if q < 19458430 then (if q < 19345039 then (if q < 19307365 then (q == 19300199) else (q == 19307365)) else (if q < 19397703 then (q == 19345039) else (q == 19397703))) else (if q < 19504792 then (if q < 19475179 then (q == 19458430) else (q == 19475179)) else (if q < 19536057 then (q == 19504792) else (q == 19536057))))) else (if q < 19723283 then (if q < 19606860 then (if q < 19589434 then (if q < 19566907 then (q == 19565052) else (q == 19566907)) else (if q < 19590111 then (q == 19589434) else (q == 19590111))) else (if q < 19649694 then (if q < 19627167 then (q == 19606860) else (q == 19627167)) else (if q < 19718593 then (q == 19649694) else (q == 19718593)))) else (if q < 19741120 then (if q < 19738810 then (if q < 19724371 then (q == 19723283) else (q == 19724371)) else (if q < 19740032 then (q == 19738810) else (q == 19740032))) else (if q < 19814709 then (if q < 19791476 then (q == 19741120) else (q == 19791476)) else (if q < 19832848 then (q == 19814709) else (if q < 19874969 then (q == 19832848) else (q == 19874969))))))))) else (if q < 21622381 then (if q < 20639555 then (if q < 20284018 then (if q < 20068088 then (if q < 20001148 then (if q < 19932440 then (if q < 19929828 then (q == 19893108) else (q == 19929828)) else (if q < 19983446 then (q == 19932440) else (q == 19983446))) else (if q < 20023866 then (if q < 20017897 then (q == 20001148) else (q == 20017897)) else (if q < 20053812 then (q == 20023866) else (q == 20053812)))) else (if q < 20160901 then (if q < 20092574 then (if q < 20084126 then (q == 20068088) else (q == 20084126)) else (if q < 20152834 then (q == 20092574) else (q == 20152834))) else (if q < 20250238 then (if q < 20192166 then (q == 20160901) else (q == 20192166)) else (if q < 20262969 then (q == 20250238) else (q == 20262969))))) else (if q < 20435580 then (if q < 20312587 then (if q < 20300643 then (if q < 20296549 then (q == 20284018) else (q == 20296549)) else (if q < 20310498 then (q == 20300643) else (q == 20310498))) else (if q < 20397229 then (if q < 20374702 then (q == 20312587) else (q == 20374702)) else (if q < 20434903 then (q == 20397229) else (q == 20434903)))) else (if q < 20488957 then (if q < 20470818 then (if q < 20452329 then (q == 20435580) else (q == 20452329)) else (if q < 20487567 then (q == 20470818) else (q == 20487567))) else (if q < 20579295 then (if q < 20505706 then (q == 20488957) else (q == 20505706)) else (if q < 20593244 then (q == 20579295) else (if q < 20609993 then (q == 20593244) else (q == 20609993))))))) else (if q < 21034165 then (if q < 20815623 then (if q < 20721636 then (if q < 20679975 then (if q < 20640643 then (q == 20639555) else (q == 20640643)) else (if q < 20704887 then (q == 20679975) else (q == 20704887))) else (if q < 20748683 then (if q < 20730981 then (q == 20721636) else (q == 20730981)) else (if q < 20765432 then (q == 20748683) else (q == 20765432)))) else (if q < 20923773 then (if q < 20906347 then (if q < 20879867 then (q == 20815623) else (q == 20879867)) else (if q < 20923096 then (q == 20906347) else (q == 20923096))) else (if q < 20983974 then (if q < 20940127 then (q == 20923773) else (q == 20940127)) else (if q < 21031553 then (q == 20983974) else (q == 21031553))))) else (if q < 21322886 then (if q < 21166510 then (if q < 21058033 then (if q < 21048178 then (q == 21034165) else (q == 21048178)) else (if q < 21108438 then (q == 21058033) else (q == 21108438))) else (if q < 21262626 then (if q < 21205842 then (q == 21166510) else (q == 21205842)) else (if q < 21266102 then (q == 21262626) else (q == 21266102)))) else (if q < 21377745 then (if q < 21357528 then (if q < 21340779 then (q == 21322886) else (q == 21340779)) else (if q < 21364694 then (q == 21357528) else (q == 21364694))) else (if q < 21471783 then (if q < 21387090 then (q == 21377745) else (q == 21387090)) else (if q < 21532043 then (q == 21471783) else (if q < 21605632 then (q == 21532043) else (q == 21605632)))))))) else (if q < 22387618 then (if q < 21950437 then (if q < 21796139 then (if q < 21707023 then (if q < 21687662 then (if q < 21640083 then (q == 21622381) else (q == 21640083)) else (if q < 21690274 then (q == 21687662) else (q == 21690274))) else (if q < 21781700 then (if q < 21731509 then (q == 21707023) else (q == 21731509)) else (if q < 21791769 then (q == 21781700) else (q == 21791769)))) else (if q < 21900246 then (if q < 21841960 then (if q < 21822619 then (q == 21796139) else (q == 21822619)) else (if q < 21883497 then (q == 21841960) else (q == 21883497))) else (if q < 21935484 then (if q < 21918735 then (q == 21900246) else (q == 21918735)) else (if q < 21936161 then (q == 21935484) else (q == 21936161))))) else (if q < 22210163 then (if q < 22070421 then (if q < 22020803 then (if q < 22013637 then (q == 21950437) else (q == 22013637)) else (if q < 22058477 then (q == 22020803) else (q == 22058477))) else (if q < 22127892 then (if q < 22074515 then (q == 22070421) else (q == 22074515)) else (if q < 22178898 then (q == 22127892) else (q == 22178898)))) else (if q < 22279578 then (if q < 22263540 then (if q < 22218230 then (q == 22210163) else (q == 22218230)) else (if q < 22278490 then (q == 22263540) else (q == 22278490))) else (if q < 22353167 then (if q < 22317252 then (q == 22279578) else (q == 22317252)) else (if q < 22367827 then (q == 22353167) else (if q < 22369916 then (q == 22367827) else (q == 22369916))))))) else (if q < 22866272 then (if q < 22631032 then (if q < 22496095 then (if q < 22454558 then (if q < 22437809 then (q == 22387618) else (q == 22437809)) else (if q < 22479470 then (q == 22454558) else (q == 22479470))) else (if q < 22556355 then (if q < 22546286 then (q == 22496095) else (q == 22546286)) else (if q < 22606546 then (q == 22556355) else (q == 22606546)))) else (if q < 22788696 then (if q < 22697972 then (if q < 22647781 then (q == 22631032) else (q == 22647781)) else (if q < 22762216 then (q == 22697972) else (q == 22762216))) else (if q < 22806012 then (if q < 22805445 then (q == 22788696) else (q == 22805445)) else (if q < 22822476 then (q == 22806012) else (if q < 22835007 then (q == 22822476) else (q == 22835007)))))) else (if q < 23289877 then (if q < 23026025 then (if q < 22973361 then (if q < 22963676 then (q == 22866272) else (q == 22963676)) else (if q < 23023936 then (q == 22973361) else (q == 23023936))) else (if q < 23135579 then (if q < 23115362 then (q == 23026025) else (q == 23115362)) else (if q < 23229617 then (q == 23135579) else (q == 23229617)))) else (if q < 23418325 then (if q < 23354081 then (if q < 23303890 then (q == 23289877) else (q == 23303890)) else (if q < 23380215 then (q == 23354081) else (q == 23380215))) else (if q < 23461554 then (if q < 23435074 then (q == 23418325) else (q == 23435074)) else (if q < 23522432 then (q == 23461554) else (if q < 23570011 then (q == 23522432) else (q == 23570011)))))))))) else (if q < 29159066 then (if q < 25953124 then (if q < 24613684 then (if q < 24037412 then (if q < 23849098 then (if q < 23771471 then (if q < 23658080 then (if q < 23589372 then (q == 23572623) else (q == 23589372)) else (if q < 23697412 then (q == 23658080) else (q == 23697412))) else (if q < 23817833 then (if q < 23801084 then (q == 23771471) else (q == 23801084)) else (if q < 23832349 then (q == 23817833) else (q == 23832349)))) else (if q < 23903152 then (if q < 23885726 then (if q < 23879948 then (q == 23849098) else (q == 23879948)) else (if q < 23902475 then (q == 23885726) else (q == 23902475))) else (if q < 23976064 then (if q < 23940826 then (q == 23903152) else (q == 23940826)) else (if q < 24036324 then (q == 23976064) else (q == 24036324))))) else (if q < 24314189 then (if q < 24185221 then (if q < 24127750 then (if q < 24075086 then (q == 24037412) else (q == 24075086)) else (if q < 24145889 then (q == 24127750) else (q == 24145889))) else (if q < 24253929 then (if q < 24245481 then (q == 24185221) else (q == 24245481)) else (if q < 24269967 then (q == 24253929) else (q == 24269967)))) else (if q < 24444947 then (if q < 24336907 then (if q < 24320158 then (q == 24314189) else (q == 24320158)) else (if q < 24405615 then (q == 24336907) else (q == 24405615))) else (if q < 24505207 then (if q < 24473942 then (q == 24444947) else (q == 24473942)) else (if q < 24563279 then (q == 24505207) else (if q < 24596935 then (q == 24563279) else (q == 24596935))))))) else (if q < 25280266 then (if q < 24892336 then (if q < 24748621 then (if q < 24731195 then (if q < 24688361 then (q == 24613684) else (q == 24688361)) else (if q < 24747944 then (q == 24731195) else (q == 24747944))) else (if q < 24801998 then (if q < 24783859 then (q == 24748621) else (q == 24783859)) else (if q < 24846025 then (q == 24801998) else (q == 24846025)))) else (if q < 25030690 then (if q < 24993016 then (if q < 24906285 then (q == 24892336) else (q == 24906285)) else (if q < 25017928 then (q == 24993016) else (q == 25017928))) else (if q < 25192908 then (if q < 25061724 then (q == 25030690) else (q == 25061724)) else (if q < 25219388 then (q == 25192908) else (q == 25219388))))) else (if q < 25579761 then (if q < 25361219 then (if q < 25344470 then (if q < 25297015 then (q == 25280266) else (q == 25297015)) else (if q < 25347206 then (q == 25344470) else (q == 25347206))) else (if q < 25518883 then (if q < 25502134 then (q == 25361219) else (q == 25502134)) else (if q < 25575667 then (q == 25518883) else (q == 25575667)))) else (if q < 25784824 then (if q < 25714021 then (if q < 25653820 then (q == 25579761) else (q == 25653820)) else (if q < 25768075 then (q == 25714021) else (q == 25768075))) else (if q < 25892864 then (if q < 25858413 then (q == 25784824) else (q == 25858413)) else (if q < 25918673 then (q == 25892864) else (if q < 25943055 then (q == 25918673) else (q == 25943055)))))))) else (if q < 27286402 then (if q < 26531271 then (if q < 26235870 then (if q < 26094741 then (if q < 26027801 then (if q < 26003315 then (q == 25953124) else (q == 26003315)) else (if q < 26044550 then (q == 26027801) else (q == 26044550))) else (if q < 26196538 then (if q < 26136278 then (q == 26094741) else (q == 26136278)) else (if q < 26231776 then (q == 26196538) else (q == 26231776)))) else (if q < 26387556 then (if q < 26370130 then (if q < 26327296 then (q == 26235870) else (q == 26327296)) else (if q < 26371518 then (q == 26370130) else (q == 26371518))) else (if q < 26478607 then (if q < 26440933 then (q == 26387556) else (q == 26440933)) else (if q < 26514522 then (q == 26478607) else (q == 26514522))))) else (if q < 26809136 then (if q < 26700659 then (if q < 26630293 then (if q < 26613544 then (q == 26531271) else (q == 26613544)) else (if q < 26666208 then (q == 26630293) else (q == 26666208))) else (if q < 26788524 then (if q < 26750850 then (q == 26700659) else (q == 26750850)) else (if q < 26792387 then (q == 26788524) else (q == 26792387)))) else (if q < 27075257 then (if q < 26944073 then (if q < 26859327 then (q == 26809136) else (q == 26859327)) else (if q < 26983405 then (q == 26944073) else (q == 26983405))) else (if q < 27119053 then (if q < 27101737 then (q == 27075257) else (q == 27101737)) else (if q < 27226142 then (q == 27119053) else (if q < 27276717 then (q == 27226142) else (q == 27276717))))))) else (if q < 28289105 then (if q < 27993704 then (if q < 27775213 then (if q < 27542658 then (if q < 27337595 then (q == 27286402) else (q == 27337595)) else (if q < 27731366 then (q == 27542658) else (q == 27731366))) else (if q < 27835473 then (if q < 27825404 then (q == 27775213) else (q == 27825404)) else (if q < 27885664 then (q == 27835473) else (q == 27885664)))) else (if q < 28145390 then (if q < 28085130 then (if q < 28010453 then (q == 27993704) else (q == 28010453)) else (if q < 28114125 then (q == 28085130) else (q == 28114125))) else (if q < 28236441 then (if q < 28198767 then (q == 28145390) else (q == 28198767)) else (if q < 28252479 then (q == 28236441) else (if q < 28253867 then (q == 28252479) else (q == 28253867)))))) else (if q < 28633199 then (if q < 28481513 then (if q < 28427459 then (if q < 28388127 then (q == 28289105) else (q == 28388127)) else (if q < 28431322 then (q == 28427459) else (q == 28431322))) else (if q < 28566970 then (if q < 28498262 then (q == 28481513) else (q == 28498262)) else (if q < 28583008 then (q == 28566970) else (q == 28583008)))) else (if q < 28849716 then (if q < 28741239 then (if q < 28670873 then (q == 28633199) else (q == 28670873)) else (if q < 28757988 then (q == 28741239) else (q == 28757988))) else (if q < 28983976 then (if q < 28909976 then (q == 28849716) else (q == 28909976)) else (if q < 29001402 then (q == 28983976) else (if q < 29044236 then (q == 29001402) else (q == 29044236))))))))) else (if q < 34171668 then (if q < 31101565 then (if q < 30205905 then (if q < 29876053 then (if q < 29593307 then (if q < 29343731 then (if q < 29326982 then (q == 29159066) else (q == 29326982)) else (if q < 29533047 then (q == 29343731) else (q == 29533047))) else (if q < 29815175 then (if q < 29657511 then (q == 29593307) else (q == 29657511)) else (if q < 29875376 then (q == 29815175) else (q == 29875376)))) else (if q < 30081116 then (if q < 30010313 then (if q < 29892802 then (q == 29876053) else (q == 29892802)) else (if q < 30027062 then (q == 30010313) else (q == 30027062))) else (if q < 30171454 then (if q < 30118790 then (q == 30081116) else (q == 30118790)) else (if q < 30189156 then (q == 30171454) else (q == 30189156))))) else (if q < 30623588 then (if q < 30449319 then (if q < 30309808 then (if q < 30256096 then (q == 30205905) else (q == 30256096)) else (if q < 30340842 then (q == 30309808) else (q == 30340842))) else (if q < 30548911 then (if q < 30488651 then (q == 30449319) else (q == 30488651)) else (if q < 30622911 then (q == 30548911) else (q == 30622911)))) else (if q < 30791648 then (if q < 30683171 then (if q < 30640337 then (q == 30623588) else (q == 30640337)) else (if q < 30774899 then (q == 30683171) else (q == 30774899))) else (if q < 30866325 then (if q < 30827563 then (q == 30791648) else (q == 30827563)) else (if q < 30926585 then (q == 30866325) else (if q < 30965917 then (q == 30926585) else (q == 30965917))))))) else (if q < 32549482 then (if q < 32071505 then (if q < 31539183 then (if q < 31296446 then (if q < 31105428 then (q == 31101565) else (q == 31105428)) else (if q < 31522434 then (q == 31296446) else (q == 31522434))) else (if q < 31757725 then (if q < 31650636 then (q == 31539183) else (q == 31650636)) else (if q < 32067642 then (q == 31757725) else (q == 32067642)))) else (if q < 32306745 then (if q < 32138445 then (if q < 32088254 then (q == 32071505) else (q == 32088254)) else (if q < 32246485 then (q == 32138445) else (q == 32246485))) else (if q < 32413834 then (if q < 32398171 then (q == 32306745) else (q == 32398171)) else (if q < 32505260 then (q == 32413834) else (q == 32505260))))) else (if q < 33054280 then (if q < 32744363 then (if q < 32723751 then (if q < 32565520 then (q == 32549482) else (q == 32565520)) else (if q < 32740500 then (q == 32723751) else (q == 32740500))) else (if q < 32832228 then (if q < 32794554 then (q == 32744363) else (q == 32794554)) else (if q < 32983914 then (q == 32832228) else (q == 32983914)))) else (if q < 33515559 then (if q < 33162757 then (if q < 33161369 then (q == 33054280) else (q == 33161369)) else (if q < 33297017 then (q == 33162757) else (q == 33297017))) else (if q < 33640023 then (if q < 33579763 then (q == 33515559) else (q == 33579763)) else (if q < 33846088 then (q == 33640023) else (if q < 34128834 then (q == 33846088) else (q == 34128834)))))))) else (if q < 37145269 then (if q < 35087940 then (if q < 34606100 then (if q < 34323354 then (if q < 34189094 then (if q < 34188417 then (q == 34171668) else (q == 34188417)) else (if q < 34263094 then (q == 34189094) else (q == 34263094))) else (if q < 34471163 then (if q < 34431831 then (q == 34323354) else (q == 34431831)) else (if q < 34502197 then (q == 34471163) else (q == 34502197)))) else (if q < 34919203 then (if q < 34784943 then (if q < 34622849 then (q == 34606100) else (q == 34622849)) else (if q < 34801692 then (q == 34784943) else (q == 34801692))) else (if q < 34936629 then (if q < 34935952 then (q == 34919203) else (q == 34935952)) else (if q < 35027680 then (q == 34936629) else (q == 35027680))))) else (if q < 36380683 then (if q < 35835475 then (if q < 35218698 then (if q < 35179366 then (q == 35087940) else (q == 35179366)) else (if q < 35278958 then (q == 35218698) else (q == 35278958))) else (if q < 36070766 then (if q < 36054017 then (q == 35835475) else (q == 36054017)) else (if q < 36228997 then (q == 36070766) else (q == 36228997)))) else (if q < 36726875 then (if q < 36559526 then (if q < 36384546 then (q == 36380683) else (q == 36384546)) else (if q < 36666615 then (q == 36559526) else (q == 36666615))) else (if q < 36818301 then (if q < 36801552 then (q == 36726875) else (q == 36801552)) else (if q < 36976532 then (q == 36818301) else (if q < 37036792 then (q == 36976532) else (q == 37036792))))))) else (if q < 39531739 then (if q < 38576135 then (if q < 38111346 then (if q < 37828600 then (if q < 37474410 then (q == 37145269) else (q == 37474410)) else (if q < 37892804 then (q == 37828600) else (q == 37892804))) else (if q < 38441875 then (if q < 38424449 then (q == 38111346) else (q == 38424449)) else (if q < 38484709 then (q == 38441875) else (q == 38484709)))) else (if q < 38919141 then (if q < 38784204 then (if q < 38767455 then (q == 38576135) else (q == 38767455)) else (if q < 38858881 then (q == 38784204) else (q == 38858881))) else (if q < 39232244 then (if q < 39097984 then (q == 38919141) else (q == 39097984)) else (if q < 39340721 then (q == 39232244) else (if q < 39514990 then (q == 39340721) else (q == 39514990)))))) else (if q < 42424387 then (if q < 40962907 then (if q < 40367058 then (if q < 40306798 then (q == 39531739) else (q == 40306798)) else (if q < 40542038 then (q == 40367058) else (q == 40542038))) else (if q < 41114593 then (if q < 40979656 then (q == 40962907) else (q == 40979656)) else (if q < 41289573 then (q == 41114593) else (q == 41289573)))) else (if q < 43171922 then (if q < 43020236 then (if q < 42737490 then (q == 42424387) else (q == 42737490)) else (if q < 43080496 then (q == 43020236) else (q == 43080496))) else (if q < 44619839 then (if q < 43828031 then (q == 43171922) else (q == 43828031)) else (if q < 45275948 then (q == 44619839) else (if q < 47333277 then (q == 45275948) else (q == 47333277)))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 144889093 17070315 hit5) (upCost.drop 0) 5 58923916 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 30) 3 47333277 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 30) 2 33361396 13971881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 29) 3 47333277 0 = false := by
  change scan (hit5) (13971881 :: downCost.drop 30) 3 47333277 0 = false
  exact scan_reassemble (hit5) 13971881 (downCost.drop 30) 3 47333277 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 29) 2 33383315 13949962 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 28) 3 47333277 0 = false := by
  change scan (hit5) (13949962 :: downCost.drop 29) 3 47333277 0 = false
  exact scan_reassemble (hit5) 13949962 (downCost.drop 29) 3 47333277 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 28) 2 33395759 13937518 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 27) 3 47333277 0 = false := by
  change scan (hit5) (13937518 :: downCost.drop 28) 3 47333277 0 = false
  exact scan_reassemble (hit5) 13937518 (downCost.drop 28) 3 47333277 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 27) 2 33439725 13893552 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 26) 3 47333277 0 = false := by
  change scan (hit5) (13893552 :: downCost.drop 27) 3 47333277 0 = false
  exact scan_reassemble (hit5) 13893552 (downCost.drop 27) 3 47333277 0
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 26) 2 33475176 13858101 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 25) 3 47333277 0 = false := by
  change scan (hit5) (13858101 :: downCost.drop 26) 3 47333277 0 = false
  exact scan_reassemble (hit5) 13858101 (downCost.drop 26) 3 47333277 0
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 25) 2 33538859 13794418 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 24) 3 47333277 0 = false := by
  change scan (hit5) (13794418 :: downCost.drop 25) 3 47333277 0 = false
  exact scan_reassemble (hit5) 13794418 (downCost.drop 25) 3 47333277 0
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 24) 2 33646305 13686972 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 23) 3 47333277 0 = false := by
  change scan (hit5) (13686972 :: downCost.drop 24) 3 47333277 0 = false
  exact scan_reassemble (hit5) 13686972 (downCost.drop 24) 3 47333277 0
    (by decide) (by decide) down5Chunk12 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 23) 2 33711018 13622259 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 22) 3 47333277 0 = false := by
  change scan (hit5) (13622259 :: downCost.drop 23) 3 47333277 0 = false
  exact scan_reassemble (hit5) 13622259 (downCost.drop 23) 3 47333277 0
    (by decide) (by decide) down5Chunk14 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 22) 2 33746395 13586882 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 21) 3 47333277 0 = false := by
  change scan (hit5) (13586882 :: downCost.drop 22) 3 47333277 0 = false
  exact scan_reassemble (hit5) 13586882 (downCost.drop 22) 3 47333277 0
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 21) 2 33823598 13509679 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 20) 3 47333277 0 = false := by
  change scan (hit5) (13509679 :: downCost.drop 21) 3 47333277 0 = false
  exact scan_reassemble (hit5) 13509679 (downCost.drop 21) 3 47333277 0
    (by decide) (by decide) down5Chunk18 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 20) 2 33865592 13467685 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 19) 3 47333277 0 = false := by
  change scan (hit5) (13467685 :: downCost.drop 20) 3 47333277 0 = false
  exact scan_reassemble (hit5) 13467685 (downCost.drop 20) 3 47333277 0
    (by decide) (by decide) down5Chunk20 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 19) 2 33956797 13376480 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 18) 3 47333277 0 = false := by
  change scan (hit5) (13376480 :: downCost.drop 19) 3 47333277 0 = false
  exact scan_reassemble (hit5) 13376480 (downCost.drop 19) 3 47333277 0
    (by decide) (by decide) down5Chunk22 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 18) 2 34361369 12971908 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 17) 3 47333277 0 = false := by
  change scan (hit5) (12971908 :: downCost.drop 18) 3 47333277 0 = false
  exact scan_reassemble (hit5) 12971908 (downCost.drop 18) 3 47333277 0
    (by decide) (by decide) down5Chunk24 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 17) 2 34504516 12828761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 16) 3 47333277 0 = false := by
  change scan (hit5) (12828761 :: downCost.drop 17) 3 47333277 0 = false
  exact scan_reassemble (hit5) 12828761 (downCost.drop 17) 3 47333277 0
    (by decide) (by decide) down5Chunk26 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 16) 2 34745247 12588030 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 15) 3 47333277 0 = false := by
  change scan (hit5) (12588030 :: downCost.drop 16) 3 47333277 0 = false
  exact scan_reassemble (hit5) 12588030 (downCost.drop 16) 3 47333277 0
    (by decide) (by decide) down5Chunk28 down5Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 15) 2 34832854 12500423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan (hit5) (downCost.drop 14) 3 47333277 0 = false := by
  change scan (hit5) (12500423 :: downCost.drop 15) 3 47333277 0 = false
  exact scan_reassemble (hit5) 12500423 (downCost.drop 15) 3 47333277 0
    (by decide) (by decide) down5Chunk30 down5Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan (hit5) (downCost.drop 14) 2 35331118 12002159 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan (hit5) (downCost.drop 13) 3 47333277 0 = false := by
  change scan (hit5) (12002159 :: downCost.drop 14) 3 47333277 0 = false
  exact scan_reassemble (hit5) 12002159 (downCost.drop 14) 3 47333277 0
    (by decide) (by decide) down5Chunk32 down5Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan (hit5) (downCost.drop 13) 2 35443623 11889654 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan (hit5) (downCost.drop 12) 3 47333277 0 = false := by
  change scan (hit5) (11889654 :: downCost.drop 13) 3 47333277 0 = false
  exact scan_reassemble (hit5) 11889654 (downCost.drop 13) 3 47333277 0
    (by decide) (by decide) down5Chunk34 down5Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan (hit5) (downCost.drop 12) 2 35808988 11524289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan (hit5) (downCost.drop 11) 3 47333277 0 = false := by
  change scan (hit5) (11524289 :: downCost.drop 12) 3 47333277 0 = false
  exact scan_reassemble (hit5) 11524289 (downCost.drop 12) 3 47333277 0
    (by decide) (by decide) down5Chunk36 down5Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan (hit5) (downCost.drop 11) 2 36218732 11114545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan (hit5) (downCost.drop 10) 3 47333277 0 = false := by
  change scan (hit5) (11114545 :: downCost.drop 11) 3 47333277 0 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 11) 3 47333277 0
    (by decide) (by decide) down5Chunk38 down5Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan (hit5) (downCost.drop 11) 2 36518251 10815026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan (hit5) (downCost.drop 11) 1 25403706 21929571 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan (hit5) (downCost.drop 10) 2 36518251 10815026 = false := by
  change scan (hit5) (11114545 :: downCost.drop 11) 2 36518251 10815026 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 11) 2 36518251 10815026
    (by decide) (by decide) down5Chunk41 down5Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan (hit5) (downCost.drop 9) 3 47333277 0 = false := by
  change scan (hit5) (10815026 :: downCost.drop 10) 3 47333277 0 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 10) 3 47333277 0
    (by decide) (by decide) down5Chunk40 down5Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan (hit5) (downCost.drop 11) 2 37009704 10323573 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan (hit5) (downCost.drop 11) 1 25895159 21438118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan (hit5) (downCost.drop 10) 2 37009704 10323573 = false := by
  change scan (hit5) (11114545 :: downCost.drop 11) 2 37009704 10323573 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 11) 2 37009704 10323573
    (by decide) (by decide) down5Chunk45 down5Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan (hit5) (downCost.drop 10) 1 26194678 21138599 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan (hit5) (downCost.drop 9) 2 37009704 10323573 = false := by
  change scan (hit5) (10815026 :: downCost.drop 10) 2 37009704 10323573 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 10) 2 37009704 10323573
    (by decide) (by decide) down5Chunk47 down5Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan (hit5) (downCost.drop 8) 3 47333277 0 = false := by
  change scan (hit5) (10323573 :: downCost.drop 9) 3 47333277 0 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 9) 3 47333277 0
    (by decide) (by decide) down5Chunk44 down5Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan (hit5) (downCost.drop 11) 2 37555040 9778237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan (hit5) (downCost.drop 11) 1 26440495 20892782 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan (hit5) (downCost.drop 10) 2 37555040 9778237 = false := by
  change scan (hit5) (11114545 :: downCost.drop 11) 2 37555040 9778237 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 11) 2 37555040 9778237
    (by decide) (by decide) down5Chunk51 down5Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan (hit5) (downCost.drop 10) 1 26740014 20593263 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan (hit5) (downCost.drop 9) 2 37555040 9778237 = false := by
  change scan (hit5) (10815026 :: downCost.drop 10) 2 37555040 9778237 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 10) 2 37555040 9778237
    (by decide) (by decide) down5Chunk53 down5Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan (hit5) (downCost.drop 9) 1 27231467 20101810 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan (hit5) (downCost.drop 8) 2 37555040 9778237 = false := by
  change scan (hit5) (10323573 :: downCost.drop 9) 2 37555040 9778237 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 9) 2 37555040 9778237
    (by decide) (by decide) down5Chunk55 down5Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan (hit5) (downCost.drop 7) 3 47333277 0 = false := by
  change scan (hit5) (9778237 :: downCost.drop 8) 3 47333277 0 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 8) 3 47333277 0
    (by decide) (by decide) down5Chunk50 down5Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan (hit5) (downCost.drop 11) 2 37749446 9583831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan (hit5) (downCost.drop 11) 1 26634901 20698376 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan (hit5) (downCost.drop 10) 2 37749446 9583831 = false := by
  change scan (hit5) (11114545 :: downCost.drop 11) 2 37749446 9583831 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 11) 2 37749446 9583831
    (by decide) (by decide) down5Chunk59 down5Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan (hit5) (downCost.drop 10) 1 26934420 20398857 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan (hit5) (downCost.drop 9) 2 37749446 9583831 = false := by
  change scan (hit5) (10815026 :: downCost.drop 10) 2 37749446 9583831 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 10) 2 37749446 9583831
    (by decide) (by decide) down5Chunk61 down5Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan (hit5) (downCost.drop 9) 1 27425873 19907404 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan (hit5) (downCost.drop 8) 2 37749446 9583831 = false := by
  change scan (hit5) (10323573 :: downCost.drop 9) 2 37749446 9583831 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 9) 2 37749446 9583831
    (by decide) (by decide) down5Chunk63 down5Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan (hit5) (downCost.drop 8) 1 27971209 19362068 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan (hit5) (downCost.drop 7) 2 37749446 9583831 = false := by
  change scan (hit5) (9778237 :: downCost.drop 8) 2 37749446 9583831 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 8) 2 37749446 9583831
    (by decide) (by decide) down5Chunk65 down5Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan (hit5) (downCost.drop 6) 3 47333277 0 = false := by
  change scan (hit5) (9583831 :: downCost.drop 7) 3 47333277 0 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 7) 3 47333277 0
    (by decide) (by decide) down5Chunk58 down5Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan (hit5) (downCost.drop 11) 2 38822697 8510580 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan (hit5) (downCost.drop 11) 1 27708152 19625125 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan (hit5) (downCost.drop 10) 2 38822697 8510580 = false := by
  change scan (hit5) (11114545 :: downCost.drop 11) 2 38822697 8510580 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 11) 2 38822697 8510580
    (by decide) (by decide) down5Chunk69 down5Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan (hit5) (downCost.drop 10) 1 28007671 19325606 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan (hit5) (downCost.drop 9) 2 38822697 8510580 = false := by
  change scan (hit5) (10815026 :: downCost.drop 10) 2 38822697 8510580 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 10) 2 38822697 8510580
    (by decide) (by decide) down5Chunk71 down5Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan (hit5) (downCost.drop 9) 1 28499124 18834153 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan (hit5) (downCost.drop 8) 2 38822697 8510580 = false := by
  change scan (hit5) (10323573 :: downCost.drop 9) 2 38822697 8510580 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 9) 2 38822697 8510580
    (by decide) (by decide) down5Chunk73 down5Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan (hit5) (downCost.drop 8) 1 29044460 18288817 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan (hit5) (downCost.drop 7) 2 38822697 8510580 = false := by
  change scan (hit5) (9778237 :: downCost.drop 8) 2 38822697 8510580 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 8) 2 38822697 8510580
    (by decide) (by decide) down5Chunk75 down5Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan (hit5) (downCost.drop 7) 1 29238866 18094411 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan (hit5) (downCost.drop 6) 2 38822697 8510580 = false := by
  change scan (hit5) (9583831 :: downCost.drop 7) 2 38822697 8510580 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 7) 2 38822697 8510580
    (by decide) (by decide) down5Chunk77 down5Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan (hit5) (downCost.drop 5) 3 47333277 0 = false := by
  change scan (hit5) (8510580 :: downCost.drop 6) 3 47333277 0 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 6) 3 47333277 0
    (by decide) (by decide) down5Chunk68 down5Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan (hit5) (downCost.drop 11) 2 39058633 8274644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk82 : scan (hit5) (downCost.drop 11) 1 27944088 19389189 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk83 : scan (hit5) (downCost.drop 10) 2 39058633 8274644 = false := by
  change scan (hit5) (11114545 :: downCost.drop 11) 2 39058633 8274644 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 11) 2 39058633 8274644
    (by decide) (by decide) down5Chunk81 down5Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk84 : scan (hit5) (downCost.drop 10) 1 28243607 19089670 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk85 : scan (hit5) (downCost.drop 9) 2 39058633 8274644 = false := by
  change scan (hit5) (10815026 :: downCost.drop 10) 2 39058633 8274644 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 10) 2 39058633 8274644
    (by decide) (by decide) down5Chunk83 down5Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk86 : scan (hit5) (downCost.drop 9) 1 28735060 18598217 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk87 : scan (hit5) (downCost.drop 8) 2 39058633 8274644 = false := by
  change scan (hit5) (10323573 :: downCost.drop 9) 2 39058633 8274644 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 9) 2 39058633 8274644
    (by decide) (by decide) down5Chunk85 down5Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk88 : scan (hit5) (downCost.drop 8) 1 29280396 18052881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk89 : scan (hit5) (downCost.drop 7) 2 39058633 8274644 = false := by
  change scan (hit5) (9778237 :: downCost.drop 8) 2 39058633 8274644 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 8) 2 39058633 8274644
    (by decide) (by decide) down5Chunk87 down5Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk90 : scan (hit5) (downCost.drop 7) 1 29474802 17858475 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk91 : scan (hit5) (downCost.drop 6) 2 39058633 8274644 = false := by
  change scan (hit5) (9583831 :: downCost.drop 7) 2 39058633 8274644 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 7) 2 39058633 8274644
    (by decide) (by decide) down5Chunk89 down5Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk92 : scan (hit5) (downCost.drop 6) 1 30548053 16785224 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk93 : scan (hit5) (downCost.drop 5) 2 39058633 8274644 = false := by
  change scan (hit5) (8510580 :: downCost.drop 6) 2 39058633 8274644 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 6) 2 39058633 8274644
    (by decide) (by decide) down5Chunk91 down5Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk94 : scan (hit5) (downCost.drop 4) 3 47333277 0 = false := by
  change scan (hit5) (8274644 :: downCost.drop 5) 3 47333277 0 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 5) 3 47333277 0
    (by decide) (by decide) down5Chunk80 down5Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk95 : scan (hit5) (downCost.drop 11) 2 39553010 7780267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk96 : scan (hit5) (downCost.drop 11) 1 28438465 18894812 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk97 : scan (hit5) (downCost.drop 10) 2 39553010 7780267 = false := by
  change scan (hit5) (11114545 :: downCost.drop 11) 2 39553010 7780267 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 11) 2 39553010 7780267
    (by decide) (by decide) down5Chunk95 down5Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk98 : scan (hit5) (downCost.drop 10) 1 28737984 18595293 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk99 : scan (hit5) (downCost.drop 9) 2 39553010 7780267 = false := by
  change scan (hit5) (10815026 :: downCost.drop 10) 2 39553010 7780267 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 10) 2 39553010 7780267
    (by decide) (by decide) down5Chunk97 down5Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk100 : scan (hit5) (downCost.drop 9) 1 29229437 18103840 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk101 : scan (hit5) (downCost.drop 8) 2 39553010 7780267 = false := by
  change scan (hit5) (10323573 :: downCost.drop 9) 2 39553010 7780267 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 9) 2 39553010 7780267
    (by decide) (by decide) down5Chunk99 down5Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk102 : scan (hit5) (downCost.drop 8) 1 29774773 17558504 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk103 : scan (hit5) (downCost.drop 7) 2 39553010 7780267 = false := by
  change scan (hit5) (9778237 :: downCost.drop 8) 2 39553010 7780267 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 8) 2 39553010 7780267
    (by decide) (by decide) down5Chunk101 down5Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk104 : scan (hit5) (downCost.drop 7) 1 29969179 17364098 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk105 : scan (hit5) (downCost.drop 6) 2 39553010 7780267 = false := by
  change scan (hit5) (9583831 :: downCost.drop 7) 2 39553010 7780267 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 7) 2 39553010 7780267
    (by decide) (by decide) down5Chunk103 down5Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk106 : scan (hit5) (downCost.drop 6) 1 31042430 16290847 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk107 : scan (hit5) (downCost.drop 5) 2 39553010 7780267 = false := by
  change scan (hit5) (8510580 :: downCost.drop 6) 2 39553010 7780267 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 6) 2 39553010 7780267
    (by decide) (by decide) down5Chunk105 down5Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk108 : scan (hit5) (downCost.drop 5) 1 31278366 16054911 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk109 : scan (hit5) (downCost.drop 4) 2 39553010 7780267 = false := by
  change scan (hit5) (8274644 :: downCost.drop 5) 2 39553010 7780267 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 5) 2 39553010 7780267
    (by decide) (by decide) down5Chunk107 down5Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk110 : scan (hit5) (downCost.drop 3) 3 47333277 0 = false := by
  change scan (hit5) (7780267 :: downCost.drop 4) 3 47333277 0 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 4) 3 47333277 0
    (by decide) (by decide) down5Chunk94 down5Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk111 : scan (hit5) (downCost.drop 11) 2 39811763 7521514 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk112 : scan (hit5) (downCost.drop 11) 1 28697218 18636059 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk113 : scan (hit5) (downCost.drop 10) 2 39811763 7521514 = false := by
  change scan (hit5) (11114545 :: downCost.drop 11) 2 39811763 7521514 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 11) 2 39811763 7521514
    (by decide) (by decide) down5Chunk111 down5Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk114 : scan (hit5) (downCost.drop 10) 1 28996737 18336540 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk115 : scan (hit5) (downCost.drop 9) 2 39811763 7521514 = false := by
  change scan (hit5) (10815026 :: downCost.drop 10) 2 39811763 7521514 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 10) 2 39811763 7521514
    (by decide) (by decide) down5Chunk113 down5Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk116 : scan (hit5) (downCost.drop 9) 1 29488190 17845087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk117 : scan (hit5) (downCost.drop 8) 2 39811763 7521514 = false := by
  change scan (hit5) (10323573 :: downCost.drop 9) 2 39811763 7521514 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 9) 2 39811763 7521514
    (by decide) (by decide) down5Chunk115 down5Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk118 : scan (hit5) (downCost.drop 8) 1 30033526 17299751 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk119 : scan (hit5) (downCost.drop 7) 2 39811763 7521514 = false := by
  change scan (hit5) (9778237 :: downCost.drop 8) 2 39811763 7521514 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 8) 2 39811763 7521514
    (by decide) (by decide) down5Chunk117 down5Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk120 : scan (hit5) (downCost.drop 7) 1 30227932 17105345 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk121 : scan (hit5) (downCost.drop 6) 2 39811763 7521514 = false := by
  change scan (hit5) (9583831 :: downCost.drop 7) 2 39811763 7521514 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 7) 2 39811763 7521514
    (by decide) (by decide) down5Chunk119 down5Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk122 : scan (hit5) (downCost.drop 6) 1 31301183 16032094 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk123 : scan (hit5) (downCost.drop 5) 2 39811763 7521514 = false := by
  change scan (hit5) (8510580 :: downCost.drop 6) 2 39811763 7521514 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 6) 2 39811763 7521514
    (by decide) (by decide) down5Chunk121 down5Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk124 : scan (hit5) (downCost.drop 5) 1 31537119 15796158 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk125 : scan (hit5) (downCost.drop 4) 2 39811763 7521514 = false := by
  change scan (hit5) (8274644 :: downCost.drop 5) 2 39811763 7521514 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 5) 2 39811763 7521514
    (by decide) (by decide) down5Chunk123 down5Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk126 : scan (hit5) (downCost.drop 4) 1 32031496 15301781 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk127 : scan (hit5) (downCost.drop 3) 2 39811763 7521514 = false := by
  change scan (hit5) (7780267 :: downCost.drop 4) 2 39811763 7521514 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 4) 2 39811763 7521514
    (by decide) (by decide) down5Chunk125 down5Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk128 : scan (hit5) (downCost.drop 2) 3 47333277 0 = false := by
  change scan (hit5) (7521514 :: downCost.drop 3) 3 47333277 0 = false
  exact scan_reassemble (hit5) 7521514 (downCost.drop 3) 3 47333277 0
    (by decide) (by decide) down5Chunk110 down5Chunk127

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk129 : scan (hit5) (downCost.drop 11) 2 41536264 5797013 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk130 : scan (hit5) (downCost.drop 11) 1 30421719 16911558 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk131 : scan (hit5) (downCost.drop 10) 2 41536264 5797013 = false := by
  change scan (hit5) (11114545 :: downCost.drop 11) 2 41536264 5797013 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 11) 2 41536264 5797013
    (by decide) (by decide) down5Chunk129 down5Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk132 : scan (hit5) (downCost.drop 10) 1 30721238 16612039 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk133 : scan (hit5) (downCost.drop 9) 2 41536264 5797013 = false := by
  change scan (hit5) (10815026 :: downCost.drop 10) 2 41536264 5797013 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 10) 2 41536264 5797013
    (by decide) (by decide) down5Chunk131 down5Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk134 : scan (hit5) (downCost.drop 9) 1 31212691 16120586 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk135 : scan (hit5) (downCost.drop 8) 2 41536264 5797013 = false := by
  change scan (hit5) (10323573 :: downCost.drop 9) 2 41536264 5797013 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 9) 2 41536264 5797013
    (by decide) (by decide) down5Chunk133 down5Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk136 : scan (hit5) (downCost.drop 8) 1 31758027 15575250 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk137 : scan (hit5) (downCost.drop 7) 2 41536264 5797013 = false := by
  change scan (hit5) (9778237 :: downCost.drop 8) 2 41536264 5797013 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 8) 2 41536264 5797013
    (by decide) (by decide) down5Chunk135 down5Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk138 : scan (hit5) (downCost.drop 7) 1 31952433 15380844 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk139 : scan (hit5) (downCost.drop 6) 2 41536264 5797013 = false := by
  change scan (hit5) (9583831 :: downCost.drop 7) 2 41536264 5797013 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 7) 2 41536264 5797013
    (by decide) (by decide) down5Chunk137 down5Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk140 : scan (hit5) (downCost.drop 6) 1 33025684 14307593 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk141 : scan (hit5) (downCost.drop 5) 2 41536264 5797013 = false := by
  change scan (hit5) (8510580 :: downCost.drop 6) 2 41536264 5797013 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 6) 2 41536264 5797013
    (by decide) (by decide) down5Chunk139 down5Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk142 : scan (hit5) (downCost.drop 5) 1 33261620 14071657 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk143 : scan (hit5) (downCost.drop 4) 2 41536264 5797013 = false := by
  change scan (hit5) (8274644 :: downCost.drop 5) 2 41536264 5797013 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 5) 2 41536264 5797013
    (by decide) (by decide) down5Chunk141 down5Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk144 : scan (hit5) (downCost.drop 4) 1 33755997 13577280 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk145 : scan (hit5) (downCost.drop 3) 2 41536264 5797013 = false := by
  change scan (hit5) (7780267 :: downCost.drop 4) 2 41536264 5797013 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 4) 2 41536264 5797013
    (by decide) (by decide) down5Chunk143 down5Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk146 : scan (hit5) (downCost.drop 3) 1 34014750 13318527 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk147 : scan (hit5) (downCost.drop 2) 2 41536264 5797013 = false := by
  change scan (hit5) (7521514 :: downCost.drop 3) 2 41536264 5797013 = false
  exact scan_reassemble (hit5) 7521514 (downCost.drop 3) 2 41536264 5797013
    (by decide) (by decide) down5Chunk145 down5Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk148 : scan (hit5) (downCost.drop 1) 3 47333277 0 = false := by
  change scan (hit5) (5797013 :: downCost.drop 2) 3 47333277 0 = false
  exact scan_reassemble (hit5) 5797013 (downCost.drop 2) 3 47333277 0
    (by decide) (by decide) down5Chunk128 down5Chunk147

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk149 : scan (hit5) (downCost.drop 11) 2 43581489 3751788 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk150 : scan (hit5) (downCost.drop 11) 1 32466944 14866333 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk151 : scan (hit5) (downCost.drop 10) 2 43581489 3751788 = false := by
  change scan (hit5) (11114545 :: downCost.drop 11) 2 43581489 3751788 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 11) 2 43581489 3751788
    (by decide) (by decide) down5Chunk149 down5Chunk150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk152 : scan (hit5) (downCost.drop 10) 1 32766463 14566814 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk153 : scan (hit5) (downCost.drop 9) 2 43581489 3751788 = false := by
  change scan (hit5) (10815026 :: downCost.drop 10) 2 43581489 3751788 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 10) 2 43581489 3751788
    (by decide) (by decide) down5Chunk151 down5Chunk152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk154 : scan (hit5) (downCost.drop 9) 1 33257916 14075361 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk155 : scan (hit5) (downCost.drop 8) 2 43581489 3751788 = false := by
  change scan (hit5) (10323573 :: downCost.drop 9) 2 43581489 3751788 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 9) 2 43581489 3751788
    (by decide) (by decide) down5Chunk153 down5Chunk154

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk156 : scan (hit5) (downCost.drop 8) 1 33803252 13530025 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk157 : scan (hit5) (downCost.drop 7) 2 43581489 3751788 = false := by
  change scan (hit5) (9778237 :: downCost.drop 8) 2 43581489 3751788 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 8) 2 43581489 3751788
    (by decide) (by decide) down5Chunk155 down5Chunk156

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk158 : scan (hit5) (downCost.drop 7) 1 33997658 13335619 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk159 : scan (hit5) (downCost.drop 6) 2 43581489 3751788 = false := by
  change scan (hit5) (9583831 :: downCost.drop 7) 2 43581489 3751788 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 7) 2 43581489 3751788
    (by decide) (by decide) down5Chunk157 down5Chunk158

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk160 : scan (hit5) (downCost.drop 6) 1 35070909 12262368 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk161 : scan (hit5) (downCost.drop 5) 2 43581489 3751788 = false := by
  change scan (hit5) (8510580 :: downCost.drop 6) 2 43581489 3751788 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 6) 2 43581489 3751788
    (by decide) (by decide) down5Chunk159 down5Chunk160

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk162 : scan (hit5) (downCost.drop 5) 1 35306845 12026432 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk163 : scan (hit5) (downCost.drop 4) 2 43581489 3751788 = false := by
  change scan (hit5) (8274644 :: downCost.drop 5) 2 43581489 3751788 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 5) 2 43581489 3751788
    (by decide) (by decide) down5Chunk161 down5Chunk162

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk164 : scan (hit5) (downCost.drop 4) 1 35801222 11532055 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk165 : scan (hit5) (downCost.drop 3) 2 43581489 3751788 = false := by
  change scan (hit5) (7780267 :: downCost.drop 4) 2 43581489 3751788 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 4) 2 43581489 3751788
    (by decide) (by decide) down5Chunk163 down5Chunk164

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk166 : scan (hit5) (downCost.drop 3) 1 36059975 11273302 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk167 : scan (hit5) (downCost.drop 2) 2 43581489 3751788 = false := by
  change scan (hit5) (7521514 :: downCost.drop 3) 2 43581489 3751788 = false
  exact scan_reassemble (hit5) 7521514 (downCost.drop 3) 2 43581489 3751788
    (by decide) (by decide) down5Chunk165 down5Chunk166

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk168 : scan (hit5) (downCost.drop 2) 1 37784476 9548801 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk169 : scan (hit5) (downCost.drop 1) 2 43581489 3751788 = false := by
  change scan (hit5) (5797013 :: downCost.drop 2) 2 43581489 3751788 = false
  exact scan_reassemble (hit5) 5797013 (downCost.drop 2) 2 43581489 3751788
    (by decide) (by decide) down5Chunk167 down5Chunk168

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 3 47333277 0 = false := by
  change scan (hit5) (3751788 :: downCost.drop 1) 3 47333277 0 = false
  exact scan_reassemble (hit5) 3751788 (downCost.drop 1) 3 47333277 0
    (by decide) (by decide) down5Chunk148 down5Chunk169

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 144889093 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 144889093 75994231 3 5 17070315 28660954 downCost upCost queries hit5 downOrder upOrder qBound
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1.H2 := SparseExchangePoints.answer
