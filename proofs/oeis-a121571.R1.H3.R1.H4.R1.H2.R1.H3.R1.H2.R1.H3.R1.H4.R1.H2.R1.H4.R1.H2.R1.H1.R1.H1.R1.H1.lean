import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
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



private def downCost : List ℕ := [2597267,2992353,3751788,5797013,7521514,7780267,8274644,8510580,9583831,9778237,10323573,10815026,11114545,11524289,11889654,12002159,12500423,12588030,12828761,12971908,13376480,13467685,13509679,13586882,13622259,13686972,13794418,13858101,13893552,13937518,13949962,13971881,13998153,14005355,14022967,14035512,14041599,14044070,14048035,14051996,14052897,14054678,14055301,14055496,14055725,14055783,14055834]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 142357548+78525776 := by decide +kernel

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
private def hit6 (q : ℕ) : Bool := (if q < 15363490 then (if q < 11882159 then (if q < 10566243 then (if q < 9893052 then (if q < 9652832 then (if q < 9468216 then (if q < 9448178 then (if q < 9428263 then (if q < 9390589 then (q == 9366148) else (q == 9390589)) else (if q < 9431429 then (q == 9428263) else (q == 9431429))) else (if q < 9450790 then (if q < 9448855 then (q == 9448178) else (q == 9448855)) else (if q < 9451467 then (q == 9450790) else (q == 9451467)))) else (if q < 9592572 then (if q < 9579949 then (if q < 9539906 then (q == 9468216) else (q == 9539906)) else (if q < 9585727 then (q == 9579949) else (q == 9585727))) else (if q < 9602476 then (if q < 9600166 then (q == 9592572) else (q == 9600166)) else (if q < 9650315 then (q == 9602476) else (q == 9650315))))) else (if q < 9746868 then (if q < 9694204 then (if q < 9679928 then (if q < 9676065 then (q == 9652832) else (q == 9676065)) else (if q < 9691592 then (q == 9679928) else (q == 9691592))) else (if q < 9730924 then (if q < 9696677 then (q == 9694204) else (q == 9696677)) else (if q < 9744258 then (q == 9730924) else (q == 9744258)))) else (if q < 9781319 then (if q < 9758792 then (if q < 9757404 then (q == 9746868) else (q == 9757404)) else (if q < 9764570 then (q == 9758792) else (q == 9764570))) else (if q < 9854908 then (if q < 9791184 then (q == 9781319) else (q == 9791184)) else (if q < 9885222 then (q == 9854908) else (q == 9885222)))))) else (if q < 10199002 then (if q < 10111594 then (if q < 10006594 then (if q < 9916256 then (if q < 9915168 then (q == 9893052) else (q == 9915168)) else (if q < 9953930 then (q == 9916256) else (q == 9953930))) else (if q < 10024733 then (if q < 10022257 then (q == 10006594) else (q == 10022257)) else (if q < 10064065 then (q == 10024733) else (q == 10064065)))) else (if q < 10173943 then (if q < 10124325 then (if q < 10113683 then (q == 10111594) else (q == 10113683)) else (if q < 10157905 then (q == 10124325) else (q == 10157905))) else (if q < 10179342 then (if q < 10175798 then (q == 10173943) else (q == 10175798)) else (if q < 10198325 then (q == 10179342) else (q == 10198325))))) else (if q < 10352786 then (if q < 10332174 then (if q < 10236058 then (if q < 10215751 then (q == 10199002) else (q == 10215751)) else (if q < 10258585 then (q == 10236058) else (q == 10258585))) else (if q < 10348923 then (if q < 10347701 then (q == 10332174) else (q == 10347701)) else (if q < 10350313 then (q == 10348923) else (q == 10350313)))) else (if q < 10440651 then (if q < 10400367 then (if q < 10367062 then (q == 10352786) else (q == 10367062)) else (if q < 10402977 then (q == 10400367) else (q == 10402977))) else (if q < 10442123 then (if q < 10441739 then (q == 10440651) else (q == 10441739)) else (if q < 10501999 then (q == 10442123) else (if q < 10541331 then (q == 10501999) else (q == 10541331)))))))) else (if q < 11202135 then (if q < 10871860 then (if q < 10724869 then (if q < 10626788 then (if q < 10592337 then (if q < 10582992 then (q == 10566243) else (q == 10582992)) else (if q < 10610039 then (q == 10592337) else (q == 10610039))) else (if q < 10676979 then (if q < 10662703 then (q == 10626788) else (q == 10662703)) else (if q < 10680842 then (q == 10676979) else (q == 10680842)))) else (if q < 10771180 then (if q < 10767703 then (if q < 10741223 then (q == 10724869) else (q == 10741223)) else (if q < 10769792 then (q == 10767703) else (q == 10769792))) else (if q < 10785129 then (if q < 10784452 then (q == 10771180) else (q == 10784452)) else (if q < 10859129 then (q == 10785129) else (q == 10859129))))) else (if q < 11071752 then (if q < 10909534 then (if q < 10896772 then (if q < 10892909 then (q == 10871860) else (q == 10892909)) else (if q < 10905440 then (q == 10896772) else (q == 10905440))) else (if q < 11027866 then (if q < 10919389 then (q == 10909534) else (q == 10919389)) else (if q < 11067198 then (q == 11027866) else (q == 11067198)))) else (if q < 11123982 then (if q < 11098232 then (if q < 11097848 then (q == 11071752) else (q == 11097848)) else (if q < 11114597 then (q == 11098232) else (q == 11114597))) else (if q < 11188186 then (if q < 11178841 then (q == 11123982) else (q == 11178841)) else (if q < 11192175 then (q == 11188186) else (q == 11192175)))))) else (if q < 11592865 then (if q < 11380978 then (if q < 11248446 then (if q < 11226050 then (if q < 11218884 then (q == 11202135) else (q == 11218884)) else (if q < 11239101 then (q == 11226050) else (q == 11239101))) else (if q < 11330527 then (if q < 11313778 then (q == 11248446) else (q == 11313778)) else (if q < 11333139 then (q == 11330527) else (q == 11333139)))) else (if q < 11515238 then (if q < 11454511 then (if q < 11397727 then (q == 11380978) else (q == 11397727)) else (if q < 11488758 then (q == 11454511) else (q == 11488758))) else (if q < 11532664 then (if q < 11531987 then (q == 11515238) else (q == 11531987)) else (if q < 11549018 then (q == 11532664) else (q == 11549018))))) else (if q < 11775401 then (if q < 11657495 then (if q < 11643056 then (if q < 11623715 then (q == 11592865) else (q == 11623715)) else (if q < 11646919 then (q == 11643056) else (q == 11646919))) else (if q < 11683975 then (if q < 11663668 then (q == 11657495) else (q == 11663668)) else (if q < 11737257 then (q == 11683975) else (q == 11737257)))) else (if q < 11814733 then (if q < 11796840 then (if q < 11780091 then (q == 11775401) else (q == 11780091)) else (if q < 11797517 then (q == 11796840) else (q == 11797517))) else (if q < 11848284 then (if q < 11821899 then (q == 11814733) else (q == 11821899)) else (if q < 11871517 then (q == 11848284) else (if q < 11874993 then (q == 11871517) else (q == 11874993))))))))) else (if q < 13443898 then (if q < 12636103 then (if q < 12319777 then (if q < 12110620 then (if q < 11989248 then (if q < 11973585 then (if q < 11931777 then (q == 11882159) else (q == 11931777)) else (if q < 11986636 then (q == 11973585) else (q == 11986636))) else (if q < 12079586 then (if q < 12040254 then (q == 11989248) else (q == 12040254)) else (if q < 12080674 then (q == 12079586) else (q == 12080674)))) else (if q < 12231272 then (if q < 12140934 then (if q < 12124896 then (q == 12110620) else (q == 12124896)) else (if q < 12214523 then (q == 12140934) else (q == 12214523))) else (if q < 12299165 then (if q < 12248974 then (q == 12231272) else (q == 12248974)) else (if q < 12315914 then (q == 12299165) else (q == 12315914))))) else (if q < 12492388 then (if q < 12405030 then (if q < 12357451 then (if q < 12340826 then (q == 12319777) else (q == 12340826)) else (if q < 12393366 then (q == 12357451) else (q == 12393366))) else (if q < 12410115 then (if q < 12407642 then (q == 12405030) else (q == 12407642)) else (if q < 12431510 then (q == 12410115) else (q == 12431510)))) else (if q < 12545052 then (if q < 12527626 then (if q < 12509137 then (q == 12492388) else (q == 12509137)) else (if q < 12544375 then (q == 12527626) else (q == 12544375))) else (if q < 12623572 then (if q < 12559328 then (q == 12545052) else (q == 12559328)) else (if q < 12629694 then (q == 12623572) else (q == 12629694)))))) else (if q < 12996935 then (if q < 12825032 then (if q < 12696363 then (if q < 12666801 then (if q < 12650052 then (q == 12636103) else (q == 12650052)) else (if q < 12667368 then (q == 12666801) else (q == 12667368))) else (if q < 12738171 then (if q < 12736783 then (q == 12696363) else (q == 12736783)) else (if q < 12787789 then (q == 12738171) else (q == 12787789)))) else (if q < 12936675 then (if q < 12872431 then (if q < 12827121 then (q == 12825032) else (q == 12827121)) else (if q < 12887381 then (q == 12872431) else (q == 12887381))) else (if q < 12976718 then (if q < 12954101 then (q == 12936675) else (q == 12954101)) else (if q < 12980581 then (q == 12976718) else (q == 12980581))))) else (if q < 13262650 then (if q < 13155177 then (if q < 13090973 then (if q < 13088361 then (q == 12996935) else (q == 13088361)) else (if q < 13104986 then (q == 13090973) else (q == 13104986))) else (if q < 13165246 then (if q < 13155561 then (q == 13155177) else (q == 13155561)) else (if q < 13215437 then (q == 13165246) else (q == 13215437)))) else (if q < 13371107 then (if q < 13296430 then (if q < 13279681 then (q == 13262650) else (q == 13279681)) else (if q < 13322910 then (q == 13296430) else (q == 13322910))) else (if q < 13414336 then (if q < 13397587 then (q == 13371107) else (q == 13397587)) else (if q < 13421502 then (q == 13414336) else (if q < 13431367 then (q == 13421502) else (q == 13431367)))))))) else (if q < 14306303 then (if q < 13905613 then (if q < 13744470 then (if q < 13662440 then (if q < 13610210 then (if q < 13572567 then (q == 13443898) else (q == 13572567)) else (if q < 13632827 then (q == 13610210) else (q == 13632827))) else (if q < 13704248 then (if q < 13679189 then (q == 13662440) else (q == 13679189)) else (if q < 13741304 then (q == 13704248) else (q == 13741304)))) else (if q < 13837420 then (if q < 13763831 then (if q < 13747082 then (q == 13744470) else (q == 13747082)) else (if q < 13764508 then (q == 13763831) else (q == 13764508))) else (if q < 13852947 then (if q < 13838508 then (q == 13837420) else (q == 13838508)) else (if q < 13898768 then (q == 13852947) else (q == 13898768))))) else (if q < 14077611 then (if q < 14027216 then (if q < 13992969 then (if q < 13989106 then (q == 13905613) else (q == 13989106)) else (if q < 14007245 then (q == 13992969) else (q == 14007245))) else (if q < 14046577 then (if q < 14043965 then (q == 14027216) else (q == 14043965)) else (if q < 14070445 then (q == 14046577) else (q == 14070445)))) else (if q < 14181514 then (if q < 14131323 then (if q < 14115285 then (q == 14077611) else (q == 14115285)) else (if q < 14167949 then (q == 14131323) else (q == 14167949))) else (if q < 14266971 then (if q < 14198263 then (q == 14181514) else (q == 14198263)) else (if q < 14275038 then (q == 14266971) else (q == 14275038)))))) else (if q < 14707381 then (if q < 14494617 then (if q < 14409975 then (if q < 14360357 then (if q < 14335298 then (q == 14306303) else (q == 14335298)) else (if q < 14377106 then (q == 14360357) else (q == 14377106))) else (if q < 14426724 then (if q < 14424635 then (q == 14409975) else (q == 14424635)) else (if q < 14488839 then (q == 14426724) else (q == 14488839)))) else (if q < 14584955 then (if q < 14512043 then (if q < 14511366 then (q == 14494617) else (q == 14511366)) else (if q < 14549717 then (q == 14512043) else (q == 14549717))) else (if q < 14645215 then (if q < 14603094 then (q == 14584955) else (q == 14603094)) else (if q < 14663354 then (q == 14645215) else (q == 14663354))))) else (if q < 14923080 then (if q < 14819024 then (if q < 14754780 then (if q < 14753692 then (q == 14707381) else (q == 14753692)) else (if q < 14794112 then (q == 14754780) else (q == 14794112))) else (if q < 14862820 then (if q < 14854372 then (q == 14819024) else (q == 14854372)) else (if q < 14879284 then (q == 14862820) else (q == 14879284)))) else (if q < 15080744 then (if q < 15037910 then (if q < 15020484 then (q == 14923080) else (q == 15020484)) else (if q < 15054264 then (q == 15037910) else (q == 15054264))) else (if q < 15172170 then (if q < 15082833 then (q == 15080744) else (q == 15082833)) else (if q < 15205826 then (q == 15172170) else (if q < 15222575 then (q == 15205826) else (q == 15222575)))))))))) else (if q < 20424066 then (if q < 17418027 then (if q < 16242029 then (if q < 15804411 then (if q < 15515176 then (if q < 15454916 then (if q < 15410889 then (if q < 15380239 then (q == 15363490) else (q == 15380239)) else (if q < 15437023 then (q == 15410889) else (q == 15437023))) else (if q < 15491882 then (if q < 15475133 then (q == 15454916) else (q == 15475133)) else (if q < 15501227 then (q == 15491882) else (q == 15501227)))) else (if q < 15694019 then (if q < 15629431 then (if q < 15626819 then (q == 15515176) else (q == 15626819)) else (if q < 15646180 then (q == 15629431) else (q == 15646180))) else (if q < 15754220 then (if q < 15719769 then (q == 15694019) else (q == 15719769)) else (if q < 15801799 then (q == 15754220) else (q == 15801799))))) else (if q < 16032872 then (if q < 15936756 then (if q < 15889157 then (if q < 15828279 then (q == 15804411) else (q == 15828279)) else (if q < 15905906 then (q == 15889157) else (q == 15905906))) else (if q < 15959960 then (if q < 15956097 then (q == 15936756) else (q == 15956097)) else (if q < 15997634 then (q == 15959960) else (q == 15997634)))) else (if q < 16127774 then (if q < 16093132 then (if q < 16050298 then (q == 16032872) else (q == 16050298)) else (if q < 16111025 then (q == 16093132) else (q == 16111025))) else (if q < 16184558 then (if q < 16134940 then (q == 16127774) else (q == 16134940)) else (if q < 16188652 then (q == 16184558) else (q == 16188652)))))) else (if q < 16745169 then (if q < 16527564 then (if q < 16392627 then (if q < 16375878 then (if q < 16302289 then (q == 16242029) else (q == 16302289)) else (if q < 16376966 then (q == 16375878) else (q == 16376966))) else (if q < 16467304 then (if q < 16393715 then (q == 16392627) else (q == 16393715)) else (if q < 16501755 then (q == 16467304) else (q == 16501755)))) else (if q < 16653743 then (if q < 16562015 then (if q < 16551946 then (q == 16527564) else (q == 16551946)) else (if q < 16612206 then (q == 16562015) else (q == 16612206))) else (if q < 16706407 then (if q < 16670492 then (q == 16653743) else (q == 16670492)) else (if q < 16720683 then (q == 16706407) else (q == 16720683))))) else (if q < 16980409 then (if q < 16902833 then (if q < 16840667 then (if q < 16805429 then (q == 16745169) else (q == 16805429)) else (if q < 16844761 then (q == 16840667) else (q == 16844761))) else (if q < 16949144 then (if q < 16936613 then (q == 16902833) else (q == 16936613)) else (if q < 16963093 then (q == 16949144) else (q == 16963093)))) else (if q < 17138073 then (if q < 17087498 then (if q < 17049824 then (q == 16980409) else (q == 17049824)) else (if q < 17123413 then (q == 17087498) else (q == 17123413))) else (if q < 17249716 then (if q < 17140162 then (q == 17138073) else (q == 17140162)) else (if q < 17401278 then (q == 17249716) else (if q < 17404014 then (q == 17401278) else (q == 17404014)))))))) else (if q < 18673398 then (if q < 18060123 then (if q < 17686760 then (if q < 17575691 then (if q < 17532462 then (if q < 17468218 then (q == 17418027) else (q == 17468218)) else (if q < 17558942 then (q == 17532462) else (q == 17558942))) else (if q < 17636569 then (if q < 17592722 then (q == 17575691) else (q == 17592722)) else (if q < 17684148 then (q == 17636569) else (q == 17684148)))) else (if q < 17946486 then (if q < 17885608 then (if q < 17710628 then (q == 17686760) else (q == 17710628)) else (if q < 17915221 then (q == 17885608) else (q == 17915221))) else (if q < 17999863 then (if q < 17975481 then (q == 17946486) else (q == 17975481)) else (if q < 18017289 then (q == 17999863) else (q == 18017289))))) else (if q < 18428326 then (if q < 18340257 then (if q < 18151549 then (if q < 18150461 then (q == 18060123) else (q == 18150461)) else (if q < 18292678 then (q == 18151549) else (q == 18292678))) else (if q < 18359618 then (if q < 18342869 then (q == 18340257) else (q == 18342869)) else (if q < 18384104 then (q == 18359618) else (q == 18384104)))) else (if q < 18571330 then (if q < 18444364 then (if q < 18434295 then (q == 18428326) else (q == 18434295)) else (if q < 18494555 then (q == 18444364) else (q == 18494555))) else (if q < 18602595 then (if q < 18588079 then (q == 18571330) else (q == 18588079)) else (if q < 18619344 then (q == 18602595) else (q == 18619344)))))) else (if q < 19458607 then (if q < 19020422 then (if q < 18845332 then (if q < 18723016 then (if q < 18711072 then (q == 18673398) else (q == 18711072)) else (if q < 18807658 then (q == 18723016) else (q == 18807658))) else (if q < 18897996 then (if q < 18862758 then (q == 18845332) else (q == 18862758)) else (if q < 18916135 then (q == 18897996) else (q == 18916135)))) else (if q < 19132065 then (if q < 19090404 then (if q < 19040213 then (q == 19020422) else (q == 19040213)) else (if q < 19107153 then (q == 19090404) else (q == 19107153))) else (if q < 19333525 then (if q < 19175861 then (q == 19132065) else (q == 19175861)) else (if q < 19394403 then (q == 19333525) else (q == 19394403))))) else (if q < 20032810 then (if q < 19767957 then (if q < 19616271 then (if q < 19518867 then (q == 19458607) else (q == 19518867)) else (if q < 19676531 then (q == 19616271) else (q == 19676531))) else (if q < 19882212 then (if q < 19788174 then (q == 19767957) else (q == 19788174)) else (if q < 19942472 then (q == 19882212) else (q == 19942472)))) else (if q < 20141938 then (if q < 20067261 then (if q < 20050512 then (q == 20032810) else (q == 20050512)) else (if q < 20117452 then (q == 20067261) else (q == 20117452))) else (if q < 20310675 then (if q < 20202198 then (q == 20141938) else (q == 20202198)) else (if q < 20345913 then (q == 20310675) else (if q < 20350007 then (q == 20345913) else (q == 20350007))))))))) else (if q < 24851362 then (if q < 22312904 then (if q < 21058210 then (if q < 20690007 then (if q < 20538321 then (if q < 20484944 then (if q < 20484267 then (q == 20424066) else (q == 20484267)) else (if q < 20501693 then (q == 20484944) else (q == 20501693))) else (if q < 20628659 then (if q < 20555070 then (q == 20538321) else (q == 20555070)) else (if q < 20688919 then (q == 20628659) else (q == 20688919)))) else (if q < 20814796 then (if q < 20780345 then (if q < 20727681 then (q == 20690007) else (q == 20727681)) else (if q < 20798047 then (q == 20780345) else (q == 20798047))) else (if q < 20906524 then (if q < 20864987 then (q == 20814796) else (q == 20864987)) else (if q < 20966784 then (q == 20906524) else (q == 20966784))))) else (if q < 21845503 then (if q < 21383790 then (if q < 21157802 then (if q < 21097542 then (q == 21058210) else (q == 21097542)) else (if q < 21215874 then (q == 21157802) else (q == 21215874))) else (if q < 21436454 then (if q < 21400539 then (q == 21383790) else (q == 21400539)) else (if q < 21714319 then (q == 21436454) else (q == 21714319)))) else (if q < 21999801 then (if q < 21932861 then (if q < 21871983 then (q == 21845503) else (q == 21871983)) else (if q < 21949610 then (q == 21932861) else (q == 21949610))) else (if q < 22228262 then (if q < 22107841 then (q == 21999801) else (q == 22107841)) else (if q < 22259527 then (q == 22228262) else (q == 22259527)))))) else (if q < 23403445 then (if q < 22747336 then (if q < 22605719 then (if q < 22545459 then (if q < 22366616 then (q == 22312904) else (q == 22366616)) else (if q < 22595650 then (q == 22545459) else (q == 22595650))) else (if q < 22680396 then (if q < 22655910 then (q == 22605719) else (q == 22655910)) else (if q < 22697145 then (q == 22680396) else (q == 22697145)))) else (if q < 23022725 then (if q < 22884371 then (if q < 22855376 then (q == 22747336) else (q == 22855376)) else (if q < 22915636 then (q == 22884371) else (q == 22915636))) else (if q < 23158373 then (if q < 23024113 then (q == 23022725) else (q == 23024113)) else (if q < 23353254 then (q == 23158373) else (q == 23353254))))) else (if q < 24303293 then (if q < 23929312 then (if q < 23707444 then (if q < 23441119 then (q == 23403445) else (q == 23441119)) else (if q < 23771648 then (q == 23707444) else (q == 23771648))) else (if q < 24124450 then (if q < 23990190 then (q == 23929312) else (q == 23990190)) else (if q < 24195253 then (q == 24124450) else (q == 24195253)))) else (if q < 24663048 then (if q < 24454979 then (if q < 24363553 then (q == 24303293) else (q == 24363553)) else (if q < 24646299 then (q == 24454979) else (q == 24646299))) else (if q < 24780559 then (if q < 24737725 then (q == 24663048) else (q == 24737725)) else (if q < 24797308 then (q == 24780559) else (if q < 24797985 then (q == 24797308) else (q == 24797985)))))))) else (if q < 29033340 then (if q < 26679657 then (if q < 25410583 then (if q < 25080054 then (if q < 24941700 then (if q < 24889036 then (q == 24851362) else (q == 24889036)) else (if q < 25040722 then (q == 24941700) else (q == 25040722))) else (if q < 25219565 then (if q < 25111088 then (q == 25080054) else (q == 25111088)) else (if q < 25393834 then (q == 25219565) else (q == 25393834)))) else (if q < 26245902 then (if q < 25696831 then (if q < 25636571 then (q == 25410583) else (q == 25636571)) else (if q < 26185642 then (q == 25696831) else (q == 26185642))) else (if q < 26527971 then (if q < 26420882 then (q == 26245902) else (q == 26420882)) else (if q < 26662908 then (q == 26527971) else (q == 26662908))))) else (if q < 27335766 then (if q < 26908691 then (if q < 26841751 then (if q < 26837888 then (q == 26679657) else (q == 26837888)) else (if q < 26858500 then (q == 26841751) else (q == 26858500))) else (if q < 27168417 then (if q < 26993437 then (q == 26908691) else (q == 26993437)) else (if q < 27275506 then (q == 27168417) else (q == 27275506)))) else (if q < 28437491 then (if q < 28285805 then (if q < 27754160 then (q == 27335766) else (q == 27754160)) else (if q < 28303231 then (q == 28285805) else (q == 28303231))) else (if q < 28720237 then (if q < 28616334 then (q == 28437491) else (q == 28616334)) else (if q < 28899080 then (q == 28720237) else (if q < 28959340 then (q == 28899080) else (q == 28959340))))))) else (if q < 31571798 then (if q < 30168154 then (if q < 29376346 then (if q < 29093600 then (if q < 29050766 then (q == 29033340) else (q == 29050766)) else (if q < 29202077 then (q == 29093600) else (q == 29202077))) else (if q < 29706875 then (if q < 29393095 then (q == 29376346) else (q == 29393095)) else (if q < 29949612 then (q == 29706875) else (q == 29949612)))) else (if q < 30915689 then (if q < 30824263 then (if q < 30498683 then (q == 30168154) else (q == 30498683)) else (if q < 30841012 then (q == 30824263) else (q == 30841012))) else (if q < 31150929 then (if q < 30975949 then (q == 30915689) else (q == 30975949)) else (if q < 31154792 then (q == 31150929) else (q == 31154792))))) else (if q < 33689387 then (if q < 33033278 then (if q < 32598846 then (if q < 31588547 then (q == 31571798) else (q == 31588547)) else (if q < 32881592 then (q == 32598846) else (q == 32881592))) else (if q < 33346381 then (if q < 33212121 then (q == 33033278) else (q == 33212121)) else (if q < 33629127 then (q == 33346381) else (q == 33629127)))) else (if q < 35228730 then (if q < 35077044 then (if q < 34481195 then (q == 33689387) else (q == 34481195)) else (if q < 35137304 then (q == 35077044) else (q == 35137304))) else (if q < 37194633 then (if q < 35884839 then (q == 35228730) else (q == 35884839)) else (if q < 37942168 then (q == 37194633) else (if q < 39390085 then (q == 37942168) else (q == 39390085)))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up6 : scan (rejectedDemand queries 142357548 9341408 hit6) (upCost.drop 0) 6 69184368 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk0 : scan (hit6) (downCost.drop 14) 3 39390085 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk1 : scan (hit6) (downCost.drop 14) 2 27865796 11524289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk2 : scan (hit6) (downCost.drop 13) 3 39390085 0 = false := by
  change scan (hit6) (11524289 :: downCost.drop 14) 3 39390085 0 = false
  exact scan_reassemble (hit6) 11524289 (downCost.drop 14) 3 39390085 0
    (by decide) (by decide) down6Chunk0 down6Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk3 : scan (hit6) (downCost.drop 13) 2 28275540 11114545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk4 : scan (hit6) (downCost.drop 12) 3 39390085 0 = false := by
  change scan (hit6) (11114545 :: downCost.drop 13) 3 39390085 0 = false
  exact scan_reassemble (hit6) 11114545 (downCost.drop 13) 3 39390085 0
    (by decide) (by decide) down6Chunk2 down6Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk5 : scan (hit6) (downCost.drop 13) 2 28575059 10815026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk6 : scan (hit6) (downCost.drop 13) 1 17460514 21929571 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk7 : scan (hit6) (downCost.drop 12) 2 28575059 10815026 = false := by
  change scan (hit6) (11114545 :: downCost.drop 13) 2 28575059 10815026 = false
  exact scan_reassemble (hit6) 11114545 (downCost.drop 13) 2 28575059 10815026
    (by decide) (by decide) down6Chunk5 down6Chunk6

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk8 : scan (hit6) (downCost.drop 11) 3 39390085 0 = false := by
  change scan (hit6) (10815026 :: downCost.drop 12) 3 39390085 0 = false
  exact scan_reassemble (hit6) 10815026 (downCost.drop 12) 3 39390085 0
    (by decide) (by decide) down6Chunk4 down6Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk9 : scan (hit6) (downCost.drop 13) 2 29066512 10323573 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk10 : scan (hit6) (downCost.drop 13) 1 17951967 21438118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk11 : scan (hit6) (downCost.drop 12) 2 29066512 10323573 = false := by
  change scan (hit6) (11114545 :: downCost.drop 13) 2 29066512 10323573 = false
  exact scan_reassemble (hit6) 11114545 (downCost.drop 13) 2 29066512 10323573
    (by decide) (by decide) down6Chunk9 down6Chunk10

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk12 : scan (hit6) (downCost.drop 12) 1 18251486 21138599 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk13 : scan (hit6) (downCost.drop 11) 2 29066512 10323573 = false := by
  change scan (hit6) (10815026 :: downCost.drop 12) 2 29066512 10323573 = false
  exact scan_reassemble (hit6) 10815026 (downCost.drop 12) 2 29066512 10323573
    (by decide) (by decide) down6Chunk11 down6Chunk12

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk14 : scan (hit6) (downCost.drop 10) 3 39390085 0 = false := by
  change scan (hit6) (10323573 :: downCost.drop 11) 3 39390085 0 = false
  exact scan_reassemble (hit6) 10323573 (downCost.drop 11) 3 39390085 0
    (by decide) (by decide) down6Chunk8 down6Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk15 : scan (hit6) (downCost.drop 13) 2 29611848 9778237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk16 : scan (hit6) (downCost.drop 13) 1 18497303 20892782 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk17 : scan (hit6) (downCost.drop 12) 2 29611848 9778237 = false := by
  change scan (hit6) (11114545 :: downCost.drop 13) 2 29611848 9778237 = false
  exact scan_reassemble (hit6) 11114545 (downCost.drop 13) 2 29611848 9778237
    (by decide) (by decide) down6Chunk15 down6Chunk16

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk18 : scan (hit6) (downCost.drop 12) 1 18796822 20593263 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk19 : scan (hit6) (downCost.drop 11) 2 29611848 9778237 = false := by
  change scan (hit6) (10815026 :: downCost.drop 12) 2 29611848 9778237 = false
  exact scan_reassemble (hit6) 10815026 (downCost.drop 12) 2 29611848 9778237
    (by decide) (by decide) down6Chunk17 down6Chunk18

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk20 : scan (hit6) (downCost.drop 11) 1 19288275 20101810 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk21 : scan (hit6) (downCost.drop 10) 2 29611848 9778237 = false := by
  change scan (hit6) (10323573 :: downCost.drop 11) 2 29611848 9778237 = false
  exact scan_reassemble (hit6) 10323573 (downCost.drop 11) 2 29611848 9778237
    (by decide) (by decide) down6Chunk19 down6Chunk20

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk22 : scan (hit6) (downCost.drop 9) 3 39390085 0 = false := by
  change scan (hit6) (9778237 :: downCost.drop 10) 3 39390085 0 = false
  exact scan_reassemble (hit6) 9778237 (downCost.drop 10) 3 39390085 0
    (by decide) (by decide) down6Chunk14 down6Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk23 : scan (hit6) (downCost.drop 13) 2 29806254 9583831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk24 : scan (hit6) (downCost.drop 13) 1 18691709 20698376 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk25 : scan (hit6) (downCost.drop 12) 2 29806254 9583831 = false := by
  change scan (hit6) (11114545 :: downCost.drop 13) 2 29806254 9583831 = false
  exact scan_reassemble (hit6) 11114545 (downCost.drop 13) 2 29806254 9583831
    (by decide) (by decide) down6Chunk23 down6Chunk24

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk26 : scan (hit6) (downCost.drop 12) 1 18991228 20398857 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk27 : scan (hit6) (downCost.drop 11) 2 29806254 9583831 = false := by
  change scan (hit6) (10815026 :: downCost.drop 12) 2 29806254 9583831 = false
  exact scan_reassemble (hit6) 10815026 (downCost.drop 12) 2 29806254 9583831
    (by decide) (by decide) down6Chunk25 down6Chunk26

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk28 : scan (hit6) (downCost.drop 11) 1 19482681 19907404 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk29 : scan (hit6) (downCost.drop 10) 2 29806254 9583831 = false := by
  change scan (hit6) (10323573 :: downCost.drop 11) 2 29806254 9583831 = false
  exact scan_reassemble (hit6) 10323573 (downCost.drop 11) 2 29806254 9583831
    (by decide) (by decide) down6Chunk27 down6Chunk28

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk30 : scan (hit6) (downCost.drop 10) 1 20028017 19362068 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk31 : scan (hit6) (downCost.drop 9) 2 29806254 9583831 = false := by
  change scan (hit6) (9778237 :: downCost.drop 10) 2 29806254 9583831 = false
  exact scan_reassemble (hit6) 9778237 (downCost.drop 10) 2 29806254 9583831
    (by decide) (by decide) down6Chunk29 down6Chunk30

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk32 : scan (hit6) (downCost.drop 8) 3 39390085 0 = false := by
  change scan (hit6) (9583831 :: downCost.drop 9) 3 39390085 0 = false
  exact scan_reassemble (hit6) 9583831 (downCost.drop 9) 3 39390085 0
    (by decide) (by decide) down6Chunk22 down6Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk33 : scan (hit6) (downCost.drop 13) 2 30879505 8510580 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk34 : scan (hit6) (downCost.drop 13) 1 19764960 19625125 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk35 : scan (hit6) (downCost.drop 12) 2 30879505 8510580 = false := by
  change scan (hit6) (11114545 :: downCost.drop 13) 2 30879505 8510580 = false
  exact scan_reassemble (hit6) 11114545 (downCost.drop 13) 2 30879505 8510580
    (by decide) (by decide) down6Chunk33 down6Chunk34

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk36 : scan (hit6) (downCost.drop 12) 1 20064479 19325606 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk37 : scan (hit6) (downCost.drop 11) 2 30879505 8510580 = false := by
  change scan (hit6) (10815026 :: downCost.drop 12) 2 30879505 8510580 = false
  exact scan_reassemble (hit6) 10815026 (downCost.drop 12) 2 30879505 8510580
    (by decide) (by decide) down6Chunk35 down6Chunk36

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk38 : scan (hit6) (downCost.drop 11) 1 20555932 18834153 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk39 : scan (hit6) (downCost.drop 10) 2 30879505 8510580 = false := by
  change scan (hit6) (10323573 :: downCost.drop 11) 2 30879505 8510580 = false
  exact scan_reassemble (hit6) 10323573 (downCost.drop 11) 2 30879505 8510580
    (by decide) (by decide) down6Chunk37 down6Chunk38

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk40 : scan (hit6) (downCost.drop 10) 1 21101268 18288817 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk41 : scan (hit6) (downCost.drop 9) 2 30879505 8510580 = false := by
  change scan (hit6) (9778237 :: downCost.drop 10) 2 30879505 8510580 = false
  exact scan_reassemble (hit6) 9778237 (downCost.drop 10) 2 30879505 8510580
    (by decide) (by decide) down6Chunk39 down6Chunk40

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk42 : scan (hit6) (downCost.drop 9) 1 21295674 18094411 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk43 : scan (hit6) (downCost.drop 8) 2 30879505 8510580 = false := by
  change scan (hit6) (9583831 :: downCost.drop 9) 2 30879505 8510580 = false
  exact scan_reassemble (hit6) 9583831 (downCost.drop 9) 2 30879505 8510580
    (by decide) (by decide) down6Chunk41 down6Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk44 : scan (hit6) (downCost.drop 7) 3 39390085 0 = false := by
  change scan (hit6) (8510580 :: downCost.drop 8) 3 39390085 0 = false
  exact scan_reassemble (hit6) 8510580 (downCost.drop 8) 3 39390085 0
    (by decide) (by decide) down6Chunk32 down6Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk45 : scan (hit6) (downCost.drop 13) 2 31115441 8274644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk46 : scan (hit6) (downCost.drop 13) 1 20000896 19389189 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk47 : scan (hit6) (downCost.drop 12) 2 31115441 8274644 = false := by
  change scan (hit6) (11114545 :: downCost.drop 13) 2 31115441 8274644 = false
  exact scan_reassemble (hit6) 11114545 (downCost.drop 13) 2 31115441 8274644
    (by decide) (by decide) down6Chunk45 down6Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk48 : scan (hit6) (downCost.drop 12) 1 20300415 19089670 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk49 : scan (hit6) (downCost.drop 11) 2 31115441 8274644 = false := by
  change scan (hit6) (10815026 :: downCost.drop 12) 2 31115441 8274644 = false
  exact scan_reassemble (hit6) 10815026 (downCost.drop 12) 2 31115441 8274644
    (by decide) (by decide) down6Chunk47 down6Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk50 : scan (hit6) (downCost.drop 11) 1 20791868 18598217 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk51 : scan (hit6) (downCost.drop 10) 2 31115441 8274644 = false := by
  change scan (hit6) (10323573 :: downCost.drop 11) 2 31115441 8274644 = false
  exact scan_reassemble (hit6) 10323573 (downCost.drop 11) 2 31115441 8274644
    (by decide) (by decide) down6Chunk49 down6Chunk50

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk52 : scan (hit6) (downCost.drop 10) 1 21337204 18052881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk53 : scan (hit6) (downCost.drop 9) 2 31115441 8274644 = false := by
  change scan (hit6) (9778237 :: downCost.drop 10) 2 31115441 8274644 = false
  exact scan_reassemble (hit6) 9778237 (downCost.drop 10) 2 31115441 8274644
    (by decide) (by decide) down6Chunk51 down6Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk54 : scan (hit6) (downCost.drop 9) 1 21531610 17858475 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk55 : scan (hit6) (downCost.drop 8) 2 31115441 8274644 = false := by
  change scan (hit6) (9583831 :: downCost.drop 9) 2 31115441 8274644 = false
  exact scan_reassemble (hit6) 9583831 (downCost.drop 9) 2 31115441 8274644
    (by decide) (by decide) down6Chunk53 down6Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk56 : scan (hit6) (downCost.drop 8) 1 22604861 16785224 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk57 : scan (hit6) (downCost.drop 7) 2 31115441 8274644 = false := by
  change scan (hit6) (8510580 :: downCost.drop 8) 2 31115441 8274644 = false
  exact scan_reassemble (hit6) 8510580 (downCost.drop 8) 2 31115441 8274644
    (by decide) (by decide) down6Chunk55 down6Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk58 : scan (hit6) (downCost.drop 6) 3 39390085 0 = false := by
  change scan (hit6) (8274644 :: downCost.drop 7) 3 39390085 0 = false
  exact scan_reassemble (hit6) 8274644 (downCost.drop 7) 3 39390085 0
    (by decide) (by decide) down6Chunk44 down6Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk59 : scan (hit6) (downCost.drop 13) 2 31609818 7780267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk60 : scan (hit6) (downCost.drop 13) 1 20495273 18894812 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk61 : scan (hit6) (downCost.drop 12) 2 31609818 7780267 = false := by
  change scan (hit6) (11114545 :: downCost.drop 13) 2 31609818 7780267 = false
  exact scan_reassemble (hit6) 11114545 (downCost.drop 13) 2 31609818 7780267
    (by decide) (by decide) down6Chunk59 down6Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk62 : scan (hit6) (downCost.drop 12) 1 20794792 18595293 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk63 : scan (hit6) (downCost.drop 11) 2 31609818 7780267 = false := by
  change scan (hit6) (10815026 :: downCost.drop 12) 2 31609818 7780267 = false
  exact scan_reassemble (hit6) 10815026 (downCost.drop 12) 2 31609818 7780267
    (by decide) (by decide) down6Chunk61 down6Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk64 : scan (hit6) (downCost.drop 11) 1 21286245 18103840 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk65 : scan (hit6) (downCost.drop 10) 2 31609818 7780267 = false := by
  change scan (hit6) (10323573 :: downCost.drop 11) 2 31609818 7780267 = false
  exact scan_reassemble (hit6) 10323573 (downCost.drop 11) 2 31609818 7780267
    (by decide) (by decide) down6Chunk63 down6Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk66 : scan (hit6) (downCost.drop 10) 1 21831581 17558504 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk67 : scan (hit6) (downCost.drop 9) 2 31609818 7780267 = false := by
  change scan (hit6) (9778237 :: downCost.drop 10) 2 31609818 7780267 = false
  exact scan_reassemble (hit6) 9778237 (downCost.drop 10) 2 31609818 7780267
    (by decide) (by decide) down6Chunk65 down6Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk68 : scan (hit6) (downCost.drop 9) 1 22025987 17364098 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk69 : scan (hit6) (downCost.drop 8) 2 31609818 7780267 = false := by
  change scan (hit6) (9583831 :: downCost.drop 9) 2 31609818 7780267 = false
  exact scan_reassemble (hit6) 9583831 (downCost.drop 9) 2 31609818 7780267
    (by decide) (by decide) down6Chunk67 down6Chunk68

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk70 : scan (hit6) (downCost.drop 8) 1 23099238 16290847 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk71 : scan (hit6) (downCost.drop 7) 2 31609818 7780267 = false := by
  change scan (hit6) (8510580 :: downCost.drop 8) 2 31609818 7780267 = false
  exact scan_reassemble (hit6) 8510580 (downCost.drop 8) 2 31609818 7780267
    (by decide) (by decide) down6Chunk69 down6Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk72 : scan (hit6) (downCost.drop 7) 1 23335174 16054911 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk73 : scan (hit6) (downCost.drop 6) 2 31609818 7780267 = false := by
  change scan (hit6) (8274644 :: downCost.drop 7) 2 31609818 7780267 = false
  exact scan_reassemble (hit6) 8274644 (downCost.drop 7) 2 31609818 7780267
    (by decide) (by decide) down6Chunk71 down6Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk74 : scan (hit6) (downCost.drop 5) 3 39390085 0 = false := by
  change scan (hit6) (7780267 :: downCost.drop 6) 3 39390085 0 = false
  exact scan_reassemble (hit6) 7780267 (downCost.drop 6) 3 39390085 0
    (by decide) (by decide) down6Chunk58 down6Chunk73

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk75 : scan (hit6) (downCost.drop 13) 2 31868571 7521514 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk76 : scan (hit6) (downCost.drop 13) 1 20754026 18636059 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk77 : scan (hit6) (downCost.drop 12) 2 31868571 7521514 = false := by
  change scan (hit6) (11114545 :: downCost.drop 13) 2 31868571 7521514 = false
  exact scan_reassemble (hit6) 11114545 (downCost.drop 13) 2 31868571 7521514
    (by decide) (by decide) down6Chunk75 down6Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk78 : scan (hit6) (downCost.drop 12) 1 21053545 18336540 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk79 : scan (hit6) (downCost.drop 11) 2 31868571 7521514 = false := by
  change scan (hit6) (10815026 :: downCost.drop 12) 2 31868571 7521514 = false
  exact scan_reassemble (hit6) 10815026 (downCost.drop 12) 2 31868571 7521514
    (by decide) (by decide) down6Chunk77 down6Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk80 : scan (hit6) (downCost.drop 11) 1 21544998 17845087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk81 : scan (hit6) (downCost.drop 10) 2 31868571 7521514 = false := by
  change scan (hit6) (10323573 :: downCost.drop 11) 2 31868571 7521514 = false
  exact scan_reassemble (hit6) 10323573 (downCost.drop 11) 2 31868571 7521514
    (by decide) (by decide) down6Chunk79 down6Chunk80

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk82 : scan (hit6) (downCost.drop 10) 1 22090334 17299751 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk83 : scan (hit6) (downCost.drop 9) 2 31868571 7521514 = false := by
  change scan (hit6) (9778237 :: downCost.drop 10) 2 31868571 7521514 = false
  exact scan_reassemble (hit6) 9778237 (downCost.drop 10) 2 31868571 7521514
    (by decide) (by decide) down6Chunk81 down6Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk84 : scan (hit6) (downCost.drop 9) 1 22284740 17105345 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk85 : scan (hit6) (downCost.drop 8) 2 31868571 7521514 = false := by
  change scan (hit6) (9583831 :: downCost.drop 9) 2 31868571 7521514 = false
  exact scan_reassemble (hit6) 9583831 (downCost.drop 9) 2 31868571 7521514
    (by decide) (by decide) down6Chunk83 down6Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk86 : scan (hit6) (downCost.drop 8) 1 23357991 16032094 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk87 : scan (hit6) (downCost.drop 7) 2 31868571 7521514 = false := by
  change scan (hit6) (8510580 :: downCost.drop 8) 2 31868571 7521514 = false
  exact scan_reassemble (hit6) 8510580 (downCost.drop 8) 2 31868571 7521514
    (by decide) (by decide) down6Chunk85 down6Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk88 : scan (hit6) (downCost.drop 7) 1 23593927 15796158 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk89 : scan (hit6) (downCost.drop 6) 2 31868571 7521514 = false := by
  change scan (hit6) (8274644 :: downCost.drop 7) 2 31868571 7521514 = false
  exact scan_reassemble (hit6) 8274644 (downCost.drop 7) 2 31868571 7521514
    (by decide) (by decide) down6Chunk87 down6Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk90 : scan (hit6) (downCost.drop 6) 1 24088304 15301781 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk91 : scan (hit6) (downCost.drop 5) 2 31868571 7521514 = false := by
  change scan (hit6) (7780267 :: downCost.drop 6) 2 31868571 7521514 = false
  exact scan_reassemble (hit6) 7780267 (downCost.drop 6) 2 31868571 7521514
    (by decide) (by decide) down6Chunk89 down6Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk92 : scan (hit6) (downCost.drop 4) 3 39390085 0 = false := by
  change scan (hit6) (7521514 :: downCost.drop 5) 3 39390085 0 = false
  exact scan_reassemble (hit6) 7521514 (downCost.drop 5) 3 39390085 0
    (by decide) (by decide) down6Chunk74 down6Chunk91

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk93 : scan (hit6) (downCost.drop 13) 2 33593072 5797013 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk94 : scan (hit6) (downCost.drop 13) 1 22478527 16911558 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk95 : scan (hit6) (downCost.drop 12) 2 33593072 5797013 = false := by
  change scan (hit6) (11114545 :: downCost.drop 13) 2 33593072 5797013 = false
  exact scan_reassemble (hit6) 11114545 (downCost.drop 13) 2 33593072 5797013
    (by decide) (by decide) down6Chunk93 down6Chunk94

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk96 : scan (hit6) (downCost.drop 12) 1 22778046 16612039 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk97 : scan (hit6) (downCost.drop 11) 2 33593072 5797013 = false := by
  change scan (hit6) (10815026 :: downCost.drop 12) 2 33593072 5797013 = false
  exact scan_reassemble (hit6) 10815026 (downCost.drop 12) 2 33593072 5797013
    (by decide) (by decide) down6Chunk95 down6Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk98 : scan (hit6) (downCost.drop 11) 1 23269499 16120586 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk99 : scan (hit6) (downCost.drop 10) 2 33593072 5797013 = false := by
  change scan (hit6) (10323573 :: downCost.drop 11) 2 33593072 5797013 = false
  exact scan_reassemble (hit6) 10323573 (downCost.drop 11) 2 33593072 5797013
    (by decide) (by decide) down6Chunk97 down6Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk100 : scan (hit6) (downCost.drop 10) 1 23814835 15575250 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk101 : scan (hit6) (downCost.drop 9) 2 33593072 5797013 = false := by
  change scan (hit6) (9778237 :: downCost.drop 10) 2 33593072 5797013 = false
  exact scan_reassemble (hit6) 9778237 (downCost.drop 10) 2 33593072 5797013
    (by decide) (by decide) down6Chunk99 down6Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk102 : scan (hit6) (downCost.drop 9) 1 24009241 15380844 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk103 : scan (hit6) (downCost.drop 8) 2 33593072 5797013 = false := by
  change scan (hit6) (9583831 :: downCost.drop 9) 2 33593072 5797013 = false
  exact scan_reassemble (hit6) 9583831 (downCost.drop 9) 2 33593072 5797013
    (by decide) (by decide) down6Chunk101 down6Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk104 : scan (hit6) (downCost.drop 8) 1 25082492 14307593 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk105 : scan (hit6) (downCost.drop 7) 2 33593072 5797013 = false := by
  change scan (hit6) (8510580 :: downCost.drop 8) 2 33593072 5797013 = false
  exact scan_reassemble (hit6) 8510580 (downCost.drop 8) 2 33593072 5797013
    (by decide) (by decide) down6Chunk103 down6Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk106 : scan (hit6) (downCost.drop 7) 1 25318428 14071657 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk107 : scan (hit6) (downCost.drop 6) 2 33593072 5797013 = false := by
  change scan (hit6) (8274644 :: downCost.drop 7) 2 33593072 5797013 = false
  exact scan_reassemble (hit6) 8274644 (downCost.drop 7) 2 33593072 5797013
    (by decide) (by decide) down6Chunk105 down6Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk108 : scan (hit6) (downCost.drop 6) 1 25812805 13577280 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk109 : scan (hit6) (downCost.drop 5) 2 33593072 5797013 = false := by
  change scan (hit6) (7780267 :: downCost.drop 6) 2 33593072 5797013 = false
  exact scan_reassemble (hit6) 7780267 (downCost.drop 6) 2 33593072 5797013
    (by decide) (by decide) down6Chunk107 down6Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk110 : scan (hit6) (downCost.drop 5) 1 26071558 13318527 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk111 : scan (hit6) (downCost.drop 4) 2 33593072 5797013 = false := by
  change scan (hit6) (7521514 :: downCost.drop 5) 2 33593072 5797013 = false
  exact scan_reassemble (hit6) 7521514 (downCost.drop 5) 2 33593072 5797013
    (by decide) (by decide) down6Chunk109 down6Chunk110

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk112 : scan (hit6) (downCost.drop 3) 3 39390085 0 = false := by
  change scan (hit6) (5797013 :: downCost.drop 4) 3 39390085 0 = false
  exact scan_reassemble (hit6) 5797013 (downCost.drop 4) 3 39390085 0
    (by decide) (by decide) down6Chunk92 down6Chunk111

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk113 : scan (hit6) (downCost.drop 13) 2 35638297 3751788 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk114 : scan (hit6) (downCost.drop 13) 1 24523752 14866333 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk115 : scan (hit6) (downCost.drop 12) 2 35638297 3751788 = false := by
  change scan (hit6) (11114545 :: downCost.drop 13) 2 35638297 3751788 = false
  exact scan_reassemble (hit6) 11114545 (downCost.drop 13) 2 35638297 3751788
    (by decide) (by decide) down6Chunk113 down6Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk116 : scan (hit6) (downCost.drop 12) 1 24823271 14566814 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk117 : scan (hit6) (downCost.drop 11) 2 35638297 3751788 = false := by
  change scan (hit6) (10815026 :: downCost.drop 12) 2 35638297 3751788 = false
  exact scan_reassemble (hit6) 10815026 (downCost.drop 12) 2 35638297 3751788
    (by decide) (by decide) down6Chunk115 down6Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk118 : scan (hit6) (downCost.drop 11) 1 25314724 14075361 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk119 : scan (hit6) (downCost.drop 10) 2 35638297 3751788 = false := by
  change scan (hit6) (10323573 :: downCost.drop 11) 2 35638297 3751788 = false
  exact scan_reassemble (hit6) 10323573 (downCost.drop 11) 2 35638297 3751788
    (by decide) (by decide) down6Chunk117 down6Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk120 : scan (hit6) (downCost.drop 10) 1 25860060 13530025 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk121 : scan (hit6) (downCost.drop 9) 2 35638297 3751788 = false := by
  change scan (hit6) (9778237 :: downCost.drop 10) 2 35638297 3751788 = false
  exact scan_reassemble (hit6) 9778237 (downCost.drop 10) 2 35638297 3751788
    (by decide) (by decide) down6Chunk119 down6Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk122 : scan (hit6) (downCost.drop 9) 1 26054466 13335619 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk123 : scan (hit6) (downCost.drop 8) 2 35638297 3751788 = false := by
  change scan (hit6) (9583831 :: downCost.drop 9) 2 35638297 3751788 = false
  exact scan_reassemble (hit6) 9583831 (downCost.drop 9) 2 35638297 3751788
    (by decide) (by decide) down6Chunk121 down6Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk124 : scan (hit6) (downCost.drop 8) 1 27127717 12262368 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk125 : scan (hit6) (downCost.drop 7) 2 35638297 3751788 = false := by
  change scan (hit6) (8510580 :: downCost.drop 8) 2 35638297 3751788 = false
  exact scan_reassemble (hit6) 8510580 (downCost.drop 8) 2 35638297 3751788
    (by decide) (by decide) down6Chunk123 down6Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk126 : scan (hit6) (downCost.drop 7) 1 27363653 12026432 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk127 : scan (hit6) (downCost.drop 6) 2 35638297 3751788 = false := by
  change scan (hit6) (8274644 :: downCost.drop 7) 2 35638297 3751788 = false
  exact scan_reassemble (hit6) 8274644 (downCost.drop 7) 2 35638297 3751788
    (by decide) (by decide) down6Chunk125 down6Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk128 : scan (hit6) (downCost.drop 6) 1 27858030 11532055 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk129 : scan (hit6) (downCost.drop 5) 2 35638297 3751788 = false := by
  change scan (hit6) (7780267 :: downCost.drop 6) 2 35638297 3751788 = false
  exact scan_reassemble (hit6) 7780267 (downCost.drop 6) 2 35638297 3751788
    (by decide) (by decide) down6Chunk127 down6Chunk128

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk130 : scan (hit6) (downCost.drop 5) 1 28116783 11273302 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk131 : scan (hit6) (downCost.drop 4) 2 35638297 3751788 = false := by
  change scan (hit6) (7521514 :: downCost.drop 5) 2 35638297 3751788 = false
  exact scan_reassemble (hit6) 7521514 (downCost.drop 5) 2 35638297 3751788
    (by decide) (by decide) down6Chunk129 down6Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk132 : scan (hit6) (downCost.drop 4) 1 29841284 9548801 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk133 : scan (hit6) (downCost.drop 3) 2 35638297 3751788 = false := by
  change scan (hit6) (5797013 :: downCost.drop 4) 2 35638297 3751788 = false
  exact scan_reassemble (hit6) 5797013 (downCost.drop 4) 2 35638297 3751788
    (by decide) (by decide) down6Chunk131 down6Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk134 : scan (hit6) (downCost.drop 2) 3 39390085 0 = false := by
  change scan (hit6) (3751788 :: downCost.drop 3) 3 39390085 0 = false
  exact scan_reassemble (hit6) 3751788 (downCost.drop 3) 3 39390085 0
    (by decide) (by decide) down6Chunk112 down6Chunk133

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk135 : scan (hit6) (downCost.drop 13) 2 36397732 2992353 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk136 : scan (hit6) (downCost.drop 13) 1 25283187 14106898 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk137 : scan (hit6) (downCost.drop 12) 2 36397732 2992353 = false := by
  change scan (hit6) (11114545 :: downCost.drop 13) 2 36397732 2992353 = false
  exact scan_reassemble (hit6) 11114545 (downCost.drop 13) 2 36397732 2992353
    (by decide) (by decide) down6Chunk135 down6Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk138 : scan (hit6) (downCost.drop 12) 1 25582706 13807379 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk139 : scan (hit6) (downCost.drop 11) 2 36397732 2992353 = false := by
  change scan (hit6) (10815026 :: downCost.drop 12) 2 36397732 2992353 = false
  exact scan_reassemble (hit6) 10815026 (downCost.drop 12) 2 36397732 2992353
    (by decide) (by decide) down6Chunk137 down6Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk140 : scan (hit6) (downCost.drop 11) 1 26074159 13315926 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk141 : scan (hit6) (downCost.drop 10) 2 36397732 2992353 = false := by
  change scan (hit6) (10323573 :: downCost.drop 11) 2 36397732 2992353 = false
  exact scan_reassemble (hit6) 10323573 (downCost.drop 11) 2 36397732 2992353
    (by decide) (by decide) down6Chunk139 down6Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk142 : scan (hit6) (downCost.drop 10) 1 26619495 12770590 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk143 : scan (hit6) (downCost.drop 9) 2 36397732 2992353 = false := by
  change scan (hit6) (9778237 :: downCost.drop 10) 2 36397732 2992353 = false
  exact scan_reassemble (hit6) 9778237 (downCost.drop 10) 2 36397732 2992353
    (by decide) (by decide) down6Chunk141 down6Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk144 : scan (hit6) (downCost.drop 9) 1 26813901 12576184 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk145 : scan (hit6) (downCost.drop 8) 2 36397732 2992353 = false := by
  change scan (hit6) (9583831 :: downCost.drop 9) 2 36397732 2992353 = false
  exact scan_reassemble (hit6) 9583831 (downCost.drop 9) 2 36397732 2992353
    (by decide) (by decide) down6Chunk143 down6Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk146 : scan (hit6) (downCost.drop 8) 1 27887152 11502933 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk147 : scan (hit6) (downCost.drop 7) 2 36397732 2992353 = false := by
  change scan (hit6) (8510580 :: downCost.drop 8) 2 36397732 2992353 = false
  exact scan_reassemble (hit6) 8510580 (downCost.drop 8) 2 36397732 2992353
    (by decide) (by decide) down6Chunk145 down6Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk148 : scan (hit6) (downCost.drop 7) 1 28123088 11266997 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk149 : scan (hit6) (downCost.drop 6) 2 36397732 2992353 = false := by
  change scan (hit6) (8274644 :: downCost.drop 7) 2 36397732 2992353 = false
  exact scan_reassemble (hit6) 8274644 (downCost.drop 7) 2 36397732 2992353
    (by decide) (by decide) down6Chunk147 down6Chunk148

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk150 : scan (hit6) (downCost.drop 6) 1 28617465 10772620 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk151 : scan (hit6) (downCost.drop 5) 2 36397732 2992353 = false := by
  change scan (hit6) (7780267 :: downCost.drop 6) 2 36397732 2992353 = false
  exact scan_reassemble (hit6) 7780267 (downCost.drop 6) 2 36397732 2992353
    (by decide) (by decide) down6Chunk149 down6Chunk150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk152 : scan (hit6) (downCost.drop 5) 1 28876218 10513867 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk153 : scan (hit6) (downCost.drop 4) 2 36397732 2992353 = false := by
  change scan (hit6) (7521514 :: downCost.drop 5) 2 36397732 2992353 = false
  exact scan_reassemble (hit6) 7521514 (downCost.drop 5) 2 36397732 2992353
    (by decide) (by decide) down6Chunk151 down6Chunk152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk154 : scan (hit6) (downCost.drop 4) 1 30600719 8789366 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk155 : scan (hit6) (downCost.drop 3) 2 36397732 2992353 = false := by
  change scan (hit6) (5797013 :: downCost.drop 4) 2 36397732 2992353 = false
  exact scan_reassemble (hit6) 5797013 (downCost.drop 4) 2 36397732 2992353
    (by decide) (by decide) down6Chunk153 down6Chunk154

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk156 : scan (hit6) (downCost.drop 3) 1 32645944 6744141 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk157 : scan (hit6) (downCost.drop 2) 2 36397732 2992353 = false := by
  change scan (hit6) (3751788 :: downCost.drop 3) 2 36397732 2992353 = false
  exact scan_reassemble (hit6) 3751788 (downCost.drop 3) 2 36397732 2992353
    (by decide) (by decide) down6Chunk155 down6Chunk156

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk158 : scan (hit6) (downCost.drop 1) 3 39390085 0 = false := by
  change scan (hit6) (2992353 :: downCost.drop 2) 3 39390085 0 = false
  exact scan_reassemble (hit6) 2992353 (downCost.drop 2) 3 39390085 0
    (by decide) (by decide) down6Chunk134 down6Chunk157

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk159 : scan (hit6) (downCost.drop 13) 2 36792818 2597267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk160 : scan (hit6) (downCost.drop 13) 1 25678273 13711812 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk161 : scan (hit6) (downCost.drop 12) 2 36792818 2597267 = false := by
  change scan (hit6) (11114545 :: downCost.drop 13) 2 36792818 2597267 = false
  exact scan_reassemble (hit6) 11114545 (downCost.drop 13) 2 36792818 2597267
    (by decide) (by decide) down6Chunk159 down6Chunk160

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk162 : scan (hit6) (downCost.drop 12) 1 25977792 13412293 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk163 : scan (hit6) (downCost.drop 11) 2 36792818 2597267 = false := by
  change scan (hit6) (10815026 :: downCost.drop 12) 2 36792818 2597267 = false
  exact scan_reassemble (hit6) 10815026 (downCost.drop 12) 2 36792818 2597267
    (by decide) (by decide) down6Chunk161 down6Chunk162

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk164 : scan (hit6) (downCost.drop 11) 1 26469245 12920840 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk165 : scan (hit6) (downCost.drop 10) 2 36792818 2597267 = false := by
  change scan (hit6) (10323573 :: downCost.drop 11) 2 36792818 2597267 = false
  exact scan_reassemble (hit6) 10323573 (downCost.drop 11) 2 36792818 2597267
    (by decide) (by decide) down6Chunk163 down6Chunk164

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk166 : scan (hit6) (downCost.drop 10) 1 27014581 12375504 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk167 : scan (hit6) (downCost.drop 9) 2 36792818 2597267 = false := by
  change scan (hit6) (9778237 :: downCost.drop 10) 2 36792818 2597267 = false
  exact scan_reassemble (hit6) 9778237 (downCost.drop 10) 2 36792818 2597267
    (by decide) (by decide) down6Chunk165 down6Chunk166

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk168 : scan (hit6) (downCost.drop 9) 1 27208987 12181098 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk169 : scan (hit6) (downCost.drop 8) 2 36792818 2597267 = false := by
  change scan (hit6) (9583831 :: downCost.drop 9) 2 36792818 2597267 = false
  exact scan_reassemble (hit6) 9583831 (downCost.drop 9) 2 36792818 2597267
    (by decide) (by decide) down6Chunk167 down6Chunk168

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk170 : scan (hit6) (downCost.drop 8) 1 28282238 11107847 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk171 : scan (hit6) (downCost.drop 7) 2 36792818 2597267 = false := by
  change scan (hit6) (8510580 :: downCost.drop 8) 2 36792818 2597267 = false
  exact scan_reassemble (hit6) 8510580 (downCost.drop 8) 2 36792818 2597267
    (by decide) (by decide) down6Chunk169 down6Chunk170

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk172 : scan (hit6) (downCost.drop 7) 1 28518174 10871911 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk173 : scan (hit6) (downCost.drop 6) 2 36792818 2597267 = false := by
  change scan (hit6) (8274644 :: downCost.drop 7) 2 36792818 2597267 = false
  exact scan_reassemble (hit6) 8274644 (downCost.drop 7) 2 36792818 2597267
    (by decide) (by decide) down6Chunk171 down6Chunk172

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk174 : scan (hit6) (downCost.drop 6) 1 29012551 10377534 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk175 : scan (hit6) (downCost.drop 5) 2 36792818 2597267 = false := by
  change scan (hit6) (7780267 :: downCost.drop 6) 2 36792818 2597267 = false
  exact scan_reassemble (hit6) 7780267 (downCost.drop 6) 2 36792818 2597267
    (by decide) (by decide) down6Chunk173 down6Chunk174

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk176 : scan (hit6) (downCost.drop 5) 1 29271304 10118781 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk177 : scan (hit6) (downCost.drop 4) 2 36792818 2597267 = false := by
  change scan (hit6) (7521514 :: downCost.drop 5) 2 36792818 2597267 = false
  exact scan_reassemble (hit6) 7521514 (downCost.drop 5) 2 36792818 2597267
    (by decide) (by decide) down6Chunk175 down6Chunk176

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk178 : scan (hit6) (downCost.drop 4) 1 30995805 8394280 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk179 : scan (hit6) (downCost.drop 3) 2 36792818 2597267 = false := by
  change scan (hit6) (5797013 :: downCost.drop 4) 2 36792818 2597267 = false
  exact scan_reassemble (hit6) 5797013 (downCost.drop 4) 2 36792818 2597267
    (by decide) (by decide) down6Chunk177 down6Chunk178

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk180 : scan (hit6) (downCost.drop 3) 1 33041030 6349055 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk181 : scan (hit6) (downCost.drop 2) 2 36792818 2597267 = false := by
  change scan (hit6) (3751788 :: downCost.drop 3) 2 36792818 2597267 = false
  exact scan_reassemble (hit6) 3751788 (downCost.drop 3) 2 36792818 2597267
    (by decide) (by decide) down6Chunk179 down6Chunk180

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk182 : scan (hit6) (downCost.drop 2) 1 33800465 5589620 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk183 : scan (hit6) (downCost.drop 1) 2 36792818 2597267 = false := by
  change scan (hit6) (2992353 :: downCost.drop 2) 2 36792818 2597267 = false
  exact scan_reassemble (hit6) 2992353 (downCost.drop 2) 2 36792818 2597267
    (by decide) (by decide) down6Chunk181 down6Chunk182

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6 : scan (hit6) (downCost.drop 0) 3 39390085 0 = false := by
  change scan (hit6) (2597267 :: downCost.drop 1) 3 39390085 0 = false
  exact scan_reassemble (hit6) 2597267 (downCost.drop 1) 3 39390085 0
    (by decide) (by decide) down6Chunk158 down6Chunk183

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row6 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=6) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 142357548 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 142357548 78525776 3 6 9341408 39135691 downCost upCost queries hit6 downOrder upOrder qBound
  · exact floor ([2597267,2992353,3751788] : List ℕ).toFinset downCost.toFinset 3 3751788 9341408
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([2482181,4121116,5878950,7761299,8417408,10474737] : List ℕ).toFinset upCost.toFinset 6 10474737 39135691
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa only [List.drop_zero] using up6
  · simpa only [List.drop_zero] using down6
  · exact hx
  · exact hy
  · exact cx
  · exact cy
  · exact hq
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=6 := by omega
  exact row6 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := SparseExchangePoints.answer
