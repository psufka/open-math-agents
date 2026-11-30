import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def hit5 (q : ℕ) : Bool := (if q < 18236401 then (if q < 13380175 then (if q < 11312777 then (if q < 10279760 then (if q < 9761387 then (if q < 9559927 then (if q < 9419058 then (if q < 9389919 then (if q < 9374819 then (if q < 9361315 then (q == 9350350) else (q == 9361315)) else (if q < 9388024 then (q == 9374819) else (q == 9388024))) else (if q < 9392578 then (if q < 9391568 then (q == 9389919) else (q == 9391568)) else (if q < 9395190 then (q == 9392578) else (if q < 9408241 then (q == 9395190) else (q == 9408241))))) else (if q < 9460907 then (if q < 9458390 then (if q < 9421575 then (q == 9419058) else (q == 9421575)) else (if q < 9460905 then (q == 9458390) else (q == 9460905))) else (if q < 9550242 then (if q < 9499667 then (q == 9460907) else (q == 9499667)) else (if q < 9552333 then (q == 9550242) else (if q < 9554943 then (q == 9552333) else (q == 9554943)))))) else (if q < 9701127 then (if q < 9615203 then (if q < 9596555 then (if q < 9566867 then (q == 9559927) else (q == 9566867)) else (if q < 9612593 then (q == 9596555) else (q == 9612593))) else (if q < 9627127 then (if q < 9623651 then (q == 9615203) else (q == 9623651)) else (if q < 9683911 then (q == 9627127) else (if q < 9687922 then (q == 9683911) else (q == 9687922))))) else (if q < 9718553 then (if q < 9704671 then (if q < 9701804 then (q == 9701127) else (q == 9701804)) else (if q < 9705348 then (q == 9704671) else (if q < 9718158 then (q == 9705348) else (q == 9718158)))) else (if q < 9724331 then (if q < 9723243 then (q == 9718553) else (q == 9723243)) else (if q < 9734907 then (q == 9724331) else (if q < 9738770 then (q == 9734907) else (q == 9738770))))))) else (if q < 10044133 then (if q < 9905779 then (if q < 9832808 then (if q < 9791436 then (if q < 9788961 then (q == 9761387) else (q == 9788961)) else (if q < 9814669 then (q == 9791436) else (q == 9814669))) else (if q < 9867450 then (if q < 9839608 then (q == 9832808) else (q == 9839608)) else (if q < 9874929 then (q == 9867450) else (if q < 9893068 then (q == 9874929) else (q == 9893068))))) else (if q < 9966657 then (if q < 9928306 then (if q < 9925696 then (q == 9905779) else (q == 9925696)) else (if q < 9948085 then (q == 9928306) else (if q < 9965980 then (q == 9948085) else (q == 9965980)))) else (if q < 9987417 then (if q < 9983406 then (q == 9966657) else (q == 9983406)) else (if q < 10017424 then (q == 9987417) else (if q < 10034173 then (q == 10017424) else (q == 10034173)))))) else (if q < 10142725 then (if q < 10068048 then (if q < 10048687 then (if q < 10047677 then (q == 10044133) else (q == 10047677)) else (if q < 10051299 then (q == 10048687) else (q == 10051299))) else (if q < 10117666 then (if q < 10100917 then (q == 10068048) else (q == 10100917)) else (if q < 10122354 then (q == 10117666) else (if q < 10139103 then (q == 10122354) else (q == 10139103))))) else (if q < 10206351 then (if q < 10169110 then (if q < 10155776 then (q == 10142725) else (q == 10155776)) else (if q < 10171720 then (q == 10169110) else (if q < 10202985 then (q == 10171720) else (q == 10202985)))) else (if q < 10211052 then (if q < 10208442 then (q == 10206351) else (q == 10208442)) else (if q < 10250198 then (q == 10211052) else (if q < 10267229 then (q == 10250198) else (q == 10267229)))))))) else (if q < 10795212 then (if q < 10523559 then (if q < 10362738 then (if q < 10310074 then (if q < 10296509 then (if q < 10283978 then (q == 10279760) else (q == 10283978)) else (if q < 10300389 then (q == 10296509) else (q == 10300389))) else (if q < 10344090 then (if q < 10310458 then (q == 10310074) else (q == 10310458)) else (if q < 10346700 then (q == 10344090) else (if q < 10360649 then (q == 10346700) else (q == 10360649))))) else (if q < 10470778 then (if q < 10400412 then (if q < 10374662 then (q == 10362738) else (q == 10374662)) else (if q < 10431446 then (q == 10400412) else (q == 10431446))) else (if q < 10485054 then (if q < 10472292 then (q == 10470778) else (q == 10472292)) else (if q < 10488917 then (q == 10485054) else (if q < 10509966 then (q == 10488917) else (q == 10509966)))))) else (if q < 10700984 then (if q < 10589110 then (if q < 10562632 then (if q < 10562630 then (q == 10523559) else (q == 10562630)) else (if q < 10579255 then (q == 10562632) else (q == 10579255))) else (if q < 10604194 then (if q < 10593204 then (q == 10589110) else (q == 10593204)) else (if q < 10639515 then (q == 10604194) else (if q < 10640603 then (q == 10639515) else (q == 10640603))))) else (if q < 10728852 then (if q < 10713515 then (if q < 10704847 then (q == 10700984) else (q == 10704847)) else (if q < 10714192 then (q == 10713515) else (if q < 10727464 then (q == 10714192) else (q == 10727464)))) else (if q < 10755038 then (if q < 10730941 then (q == 10728852) else (q == 10730941)) else (if q < 10771787 then (q == 10755038) else (if q < 10773775 then (q == 10771787) else (q == 10773775))))))) else (if q < 11057993 then (if q < 10893161 then (if q < 10835941 then (if q < 10798834 then (if q < 10798267 then (q == 10795212) else (q == 10798267)) else (if q < 10815583 then (q == 10798834) else (q == 10815583))) else (if q < 10871856 then (if q < 10840495 then (q == 10835941) else (q == 10840495)) else (if q < 10879827 then (q == 10871856) else (if q < 10888605 then (q == 10879827) else (q == 10888605))))) else (if q < 11000250 then (if q < 10940087 then (if q < 10906307 then (q == 10893161) else (q == 10906307)) else (if q < 10956498 then (q == 10940087) else (if q < 10973247 then (q == 10956498) else (q == 10973247)))) else (if q < 11031513 then (if q < 11014764 then (q == 11000250) else (q == 11014764)) else (if q < 11034125 then (q == 11031513) else (if q < 11056521 then (q == 11034125) else (q == 11056521)))))) else (if q < 11182824 then (if q < 11145858 then (if q < 11108184 then (if q < 11060510 then (q == 11057993) else (q == 11060510)) else (if q < 11123241 then (q == 11108184) else (q == 11123241))) else (if q < 11149721 then (if q < 11149402 then (q == 11145858) else (q == 11149402)) else (if q < 11166075 then (q == 11149721) else (if q < 11166470 then (q == 11166075) else (q == 11166470))))) else (if q < 11235490 then (if q < 11216661 then (if q < 11183501 then (q == 11182824) else (q == 11183501)) else (if q < 11218739 then (q == 11216661) else (if q < 11218741 then (q == 11218739) else (q == 11218741)))) else (if q < 11262586 then (if q < 11257501 then (q == 11235490) else (q == 11257501)) else (if q < 11272268 then (q == 11262586) else (if q < 11310167 then (q == 11272268) else (q == 11310167))))))))) else (if q < 12243129 then (if q < 11801967 then (if q < 11570271 then (if q < 11387050 then (if q < 11340739 then (if q < 11322846 then (if q < 11317761 then (q == 11312777) else (q == 11317761)) else (if q < 11324701 then (q == 11322846) else (q == 11324701))) else (if q < 11370427 then (if q < 11357093 then (q == 11340739) else (q == 11357093)) else (if q < 11373037 then (q == 11370427) else (if q < 11384961 then (q == 11373037) else (q == 11384961))))) else (if q < 11478904 then (if q < 11465570 then (if q < 11427896 then (q == 11387050) else (q == 11427896)) else (if q < 11476387 then (q == 11465570) else (q == 11476387))) else (if q < 11496604 then (if q < 11492050 then (q == 11478904) else (q == 11492050)) else (if q < 11544714 then (q == 11496604) else (if q < 11549270 then (q == 11544714) else (q == 11549270)))))) else (if q < 11656359 then (if q < 11600507 then (if q < 11587020 then (if q < 11583476 then (q == 11570271) else (q == 11583476)) else (if q < 11590642 then (q == 11587020) else (q == 11590642))) else (if q < 11617256 then (if q < 11605592 then (q == 11600507) else (q == 11605592)) else (if q < 11643736 then (q == 11617256) else (if q < 11650902 then (q == 11643736) else (q == 11650902))))) else (if q < 11745251 then (if q < 11690234 then (if q < 11687622 then (q == 11656359) else (q == 11687622)) else (if q < 11739852 then (q == 11690234) else (if q < 11741240 then (q == 11739852) else (q == 11741240)))) else (if q < 11781660 then (if q < 11779350 then (q == 11745251) else (q == 11779350)) else (if q < 11792007 then (q == 11781660) else (if q < 11796099 then (q == 11792007) else (q == 11796099))))))) else (if q < 11968886 then (if q < 11896937 then (if q < 11818716 then (if q < 11808045 then (if q < 11805511 then (q == 11801967) else (q == 11805511)) else (if q < 11810655 then (q == 11808045) else (q == 11810655))) else (if q < 11841920 then (if q < 11822579 then (q == 11818716) else (q == 11822579)) else (if q < 11848329 then (q == 11841920) else (if q < 11872770 then (q == 11848329) else (q == 11872770))))) else (if q < 11931036 then (if q < 11918695 then (if q < 11913610 then (q == 11896937) else (q == 11913610)) else (if q < 11928377 then (q == 11918695) else (if q < 11930359 then (q == 11928377) else (q == 11930359)))) else (if q < 11933648 then (if q < 11932971 then (q == 11931036) else (q == 11932971)) else (if q < 11950397 then (q == 11933648) else (if q < 11966276 then (q == 11950397) else (q == 11966276)))))) else (if q < 12132496 then (if q < 12070381 then (if q < 11985635 then (if q < 11983025 then (q == 11968886) else (q == 11983025)) else (if q < 12067908 then (q == 11985635) else (q == 12067908))) else (if q < 12084657 then (if q < 12074753 then (q == 12070381) else (q == 12074753)) else (if q < 12088700 then (q == 12084657) else (if q < 12120572 then (q == 12088700) else (q == 12120572))))) else (if q < 12178858 then (if q < 12148901 then (if q < 12135013 then (q == 12132496) else (q == 12135013)) else (if q < 12158246 then (q == 12148901) else (if q < 12162109 then (q == 12158246) else (q == 12162109)))) else (if q < 12226439 then (if q < 12213105 then (q == 12178858) else (q == 12213105)) else (if q < 12229049 then (q == 12226439) else (if q < 12239585 then (q == 12229049) else (q == 12239585)))))))) else (if q < 12831104 then (if q < 12556101 then (if q < 12397349 then (if q < 12337089 then (if q < 12263500 then (if q < 12246751 then (q == 12243129) else (q == 12246751)) else (if q < 12273365 then (q == 12263500) else (q == 12273365))) else (if q < 12353127 then (if q < 12351038 then (q == 12337089) else (q == 12351038)) else (if q < 12367403 then (q == 12353127) else (if q < 12367787 then (q == 12367403) else (q == 12367787))))) else (if q < 12488775 then (if q < 12437769 then (if q < 12398437 then (q == 12397349) else (q == 12398437)) else (if q < 12462681 then (q == 12437769) else (if q < 12479430 then (q == 12462681) else (q == 12479430)))) else (if q < 12529621 then (if q < 12504438 then (q == 12488775) else (q == 12504438)) else (if q < 12546246 then (q == 12529621) else (if q < 12553046 then (q == 12546246) else (q == 12553046)))))) else (if q < 12697932 then (if q < 12646439 then (if q < 12595864 then (if q < 12593775 then (q == 12556101) else (q == 12593775)) else (if q < 12606506 then (q == 12595864) else (q == 12606506))) else (if q < 12661523 then (if q < 12656124 then (q == 12646439) else (q == 12656124)) else (if q < 12680506 then (q == 12661523) else (if q < 12681183 then (q == 12680506) else (q == 12681183))))) else (if q < 12788656 then (if q < 12758084 then (if q < 12740766 then (q == 12697932) else (q == 12740766)) else (if q < 12762176 then (q == 12758084) else (if q < 12784793 then (q == 12762176) else (q == 12784793)))) else (if q < 12814355 then (if q < 12805010 then (q == 12788656) else (q == 12805010)) else (if q < 12818344 then (q == 12814355) else (if q < 12822436 then (q == 12818344) else (q == 12822436))))))) else (if q < 13135539 then (if q < 12963636 then (if q < 12882548 then (if q < 12838847 then (if q < 12834967 then (q == 12831104) else (q == 12834967)) else (if q < 12855596 then (q == 12838847) else (q == 12855596))) else (if q < 12896436 then (if q < 12885158 then (q == 12882548) else (q == 12885158)) else (if q < 12924304 then (q == 12896436) else (if q < 12956696 then (q == 12924304) else (q == 12956696))))) else (if q < 13098573 then (if q < 13023896 then (if q < 13023512 then (q == 12963636) else (q == 13023512)) else (if q < 13048424 then (q == 13023896) else (if q < 13065173 then (q == 13048424) else (q == 13065173)))) else (if q < 13101090 then (if q < 13101088 then (q == 13098573) else (q == 13101088)) else (if q < 13115322 then (q == 13101090) else (if q < 13117839 then (q == 13115322) else (q == 13117839)))))) else (if q < 13266633 then (if q < 13223404 then (if q < 13185730 then (if q < 13144884 then (q == 13135539) else (q == 13144884)) else (if q < 13207050 then (q == 13185730) else (q == 13207050))) else (if q < 13239442 then (if q < 13229577 then (q == 13223404) else (q == 13229577)) else (if q < 13249884 then (q == 13239442) else (if q < 13251973 then (q == 13249884) else (q == 13251973))))) else (if q < 13344854 then (if q < 13289837 then (if q < 13267310 then (q == 13266633) else (q == 13267310)) else (if q < 13302548 then (q == 13289837) else (if q < 13341310 then (q == 13302548) else (q == 13341310)))) else (if q < 13363426 then (if q < 13354041 then (q == 13344854) else (q == 13354041)) else (if q < 13375090 then (q == 13363426) else (if q < 13378953 then (q == 13375090) else (q == 13378953)))))))))) else (if q < 15637742 then (if q < 14468817 then (if q < 13865374 then (if q < 13661022 then (if q < 13552545 then (if q < 13430942 then (if q < 13414193 then (if q < 13401570 then (q == 13380175) else (q == 13401570)) else (if q < 13418285 then (q == 13414193) else (q == 13418285))) else (if q < 13440902 then (if q < 13431619 then (q == 13430942) else (q == 13431619)) else (if q < 13511705 then (q == 13440902) else (if q < 13549379 then (q == 13511705) else (q == 13549379))))) else (if q < 13569971 then (if q < 13565879 then (if q < 13553933 then (q == 13552545) else (q == 13553933)) else (if q < 13568489 then (q == 13565879) else (q == 13568489))) else (if q < 13580413 then (if q < 13572583 then (q == 13569971) else (q == 13572583)) else (if q < 13606163 then (q == 13580413) else (if q < 13627600 then (q == 13606163) else (q == 13627600)))))) else (if q < 13771431 then (if q < 13701065 then (if q < 13684316 then (if q < 13674356 then (q == 13661022) else (q == 13674356)) else (if q < 13687860 then (q == 13684316) else (q == 13687860))) else (if q < 13708231 then (if q < 13706843 then (q == 13701065) else (q == 13706843)) else (if q < 13713688 then (q == 13708231) else (if q < 13721282 then (q == 13713688) else (q == 13721282))))) else (if q < 13812708 then (if q < 13795959 then (if q < 13773948 then (q == 13771431) else (q == 13773948)) else (if q < 13797181 then (q == 13795959) else (if q < 13801044 then (q == 13797181) else (q == 13801044)))) else (if q < 13848625 then (if q < 13815320 then (q == 13812708) else (q == 13815320)) else (if q < 13851235 then (q == 13848625) else (if q < 13863159 then (q == 13851235) else (q == 13863159))))))) else (if q < 14145849 then (if q < 14014168 then (if q < 13936692 then (if q < 13879908 then (if q < 13867984 then (q == 13865374) else (q == 13867984)) else (if q < 13885686 then (q == 13879908) else (q == 13885686))) else (if q < 13976024 then (if q < 13970939 then (q == 13936692) else (q == 13970939)) else (if q < 13997419 then (q == 13976024) else (if q < 14000963 then (q == 13997419) else (q == 14000963))))) else (if q < 14075046 then (if q < 14031199 then (if q < 14014845 then (q == 14014168) else (q == 14014845)) else (if q < 14036284 then (q == 14031199) else (if q < 14037372 then (q == 14036284) else (q == 14037372)))) else (if q < 14125237 then (if q < 14110961 then (q == 14075046) else (q == 14110961)) else (if q < 14127710 then (q == 14125237) else (if q < 14129100 then (q == 14127710) else (q == 14129100)))))) else (if q < 14304080 then (if q < 14279021 then (if q < 14232710 then (if q < 14219438 then (q == 14145849) else (q == 14219438)) else (if q < 14262272 then (q == 14232710) else (q == 14262272))) else (if q < 14283709 then (if q < 14279698 then (q == 14279021) else (q == 14279698)) else (if q < 14296914 then (q == 14283709) else (if q < 14300458 then (q == 14296914) else (q == 14300458))))) else (if q < 14364340 then (if q < 14330465 then (if q < 14320118 then (q == 14304080) else (q == 14320118)) else (if q < 14353698 then (q == 14330465) else (if q < 14357174 then (q == 14353698) else (q == 14357174)))) else (if q < 14435395 then (if q < 14413958 then (q == 14364340) else (q == 14413958)) else (if q < 14453290 then (q == 14435395) else (if q < 14455766 then (q == 14453290) else (q == 14455766)))))))) else (if q < 15068079 then (if q < 14783819 then (if q < 14580270 then (if q < 14524093 then (if q < 14520010 then (if q < 14471429 then (q == 14468817) else (q == 14471429)) else (if q < 14521483 then (q == 14520010) else (q == 14521483))) else (if q < 14561767 then (if q < 14546490 then (q == 14524093) else (q == 14546490)) else (if q < 14562855 then (q == 14561767) else (if q < 14563239 then (q == 14562855) else (q == 14563239))))) else (if q < 14687359 then (if q < 14613430 then (if q < 14592801 then (q == 14580270) else (q == 14592801)) else (if q < 14623115 then (q == 14613430) else (q == 14623115))) else (if q < 14713453 then (if q < 14696704 then (q == 14687359) else (q == 14696704)) else (if q < 14731155 then (q == 14713453) else (if q < 14781346 then (q == 14731155) else (q == 14781346)))))) else (if q < 14892296 then (if q < 14845985 then (if q < 14801958 then (if q < 14798095 then (q == 14783819) else (q == 14798095)) else (if q < 14823007 then (q == 14801958) else (q == 14823007))) else (if q < 14875547 then (if q < 14862339 then (q == 14845985) else (q == 14862339)) else (if q < 14875673 then (q == 14875547) else (if q < 14888819 then (q == 14875673) else (q == 14888819))))) else (if q < 15014025 then (if q < 14980245 then (if q < 14906245 then (q == 14892296) else (q == 14906245)) else (if q < 14997276 then (q == 14980245) else (if q < 15009807 then (q == 14997276) else (q == 15009807)))) else (if q < 15026556 then (if q < 15017888 then (q == 15014025) else (q == 15017888)) else (if q < 15027233 then (q == 15026556) else (if q < 15040505 then (q == 15027233) else (q == 15040505))))))) else (if q < 15347166 then (if q < 15219348 then (if q < 15148982 then (if q < 15111875 then (if q < 15105753 then (q == 15068079) else (q == 15105753)) else (if q < 15132233 then (q == 15111875) else (q == 15132233))) else (if q < 15184897 then (if q < 15176119 then (q == 15148982) else (q == 15176119)) else (if q < 15192868 then (q == 15184897) else (if q < 15218964 then (q == 15192868) else (q == 15218964))))) else (if q < 15309302 then (if q < 15269539 then (if q < 15245098 then (q == 15219348) else (q == 15245098)) else (if q < 15296542 then (q == 15269539) else (if q < 15307213 then (q == 15296542) else (q == 15307213)))) else (if q < 15323251 then (if q < 15313291 then (q == 15309302) else (q == 15313291)) else (if q < 15327805 then (q == 15323251) else (if q < 15330417 then (q == 15327805) else (q == 15330417)))))) else (if q < 15502094 then (if q < 15436282 then (if q < 15418856 then (if q < 15369562 then (q == 15347166) else (q == 15369562)) else (if q < 15434894 then (q == 15418856) else (q == 15434894))) else (if q < 15462762 then (if q < 15458899 then (q == 15436282) else (q == 15458899)) else (if q < 15471522 then (q == 15462762) else (if q < 15479116 then (q == 15471522) else (q == 15479116))))) else (if q < 15575627 then (if q < 15558878 then (if q < 15531782 then (q == 15502094) else (q == 15531782)) else (if q < 15570542 then (q == 15558878) else (if q < 15573154 then (q == 15570542) else (q == 15573154)))) else (if q < 15623208 then (if q < 15609874 then (q == 15575627) else (q == 15609874)) else (if q < 15625818 then (q == 15623208) else (if q < 15636354 then (q == 15625818) else (q == 15636354))))))))) else (if q < 16946148 then (if q < 16279317 then (if q < 15943015 then (if q < 15853288 then (if q < 15761862 then (if q < 15670134 then (if q < 15653780 then (q == 15637742) else (q == 15653780)) else (if q < 15744831 then (q == 15670134) else (q == 15744831))) else (if q < 15768035 then (if q < 15764172 then (q == 15761862) else (q == 15764172)) else (if q < 15778611 then (q == 15768035) else (if q < 15805091 then (q == 15778611) else (q == 15805091))))) else (if q < 15896517 then (if q < 15879768 then (if q < 15858373 then (q == 15853288) else (q == 15858373)) else (if q < 15883312 then (q == 15879768) else (q == 15883312))) else (if q < 15903683 then (if q < 15901207 then (q == 15896517) else (q == 15901207)) else (if q < 15913548 then (q == 15903683) else (if q < 15918633 then (q == 15913548) else (q == 15918633)))))) else (if q < 16094701 then (if q < 16052893 then (if q < 15992633 then (if q < 15969400 then (q == 15943015) else (q == 15969400)) else (if q < 16003275 then (q == 15992633) else (q == 16003275))) else (if q < 16058292 then (if q < 16054748 then (q == 16052893) else (q == 16054748)) else (if q < 16077952 then (q == 16058292) else (if q < 16092391 then (q == 16077952) else (q == 16092391))))) else (if q < 16226651 then (if q < 16144621 then (if q < 16115008 then (q == 16094701) else (q == 16115008)) else (if q < 16161370 then (q == 16144621) else (if q < 16186429 then (q == 16161370) else (q == 16186429)))) else (if q < 16231736 then (if q < 16229263 then (q == 16226651) else (q == 16229263)) else (if q < 16246012 then (q == 16231736) else (if q < 16246689 then (q == 16246012) else (q == 16246689))))))) else (if q < 16613504 then (if q < 16461942 then (if q < 16335639 then (if q < 16319601 then (if q < 16281927 then (q == 16279317) else (q == 16281927)) else (if q < 16320689 then (q == 16319601) else (q == 16320689))) else (if q < 16387794 then (if q < 16380949 then (q == 16335639) else (q == 16380949)) else (if q < 16420281 then (q == 16387794) else (if q < 16445193 then (q == 16420281) else (q == 16445193))))) else (if q < 16526146 then (if q < 16475150 then (if q < 16471287 then (q == 16461942) else (q == 16471287)) else (if q < 16509397 then (q == 16475150) else (if q < 16514482 then (q == 16509397) else (q == 16514482)))) else (if q < 16552626 then (if q < 16528758 then (q == 16526146) else (q == 16528758)) else (if q < 16559792 then (q == 16552626) else (if q < 16603819 then (q == 16559792) else (q == 16603819)))))) else (if q < 16757219 then (if q < 16664079 then (if q < 16650130 then (if q < 16648742 then (q == 16613504) else (q == 16648742)) else (if q < 16663695 then (q == 16650130) else (q == 16663695))) else (if q < 16680444 then (if q < 16666168 then (q == 16664079) else (q == 16666168)) else (if q < 16744688 then (q == 16680444) else (if q < 16750810 then (q == 16744688) else (q == 16750810))))) else (if q < 16842538 then (if q < 16775722 then (if q < 16771168 then (q == 16757219) else (q == 16771168)) else (if q < 16788484 then (q == 16775722) else (if q < 16817479 then (q == 16788484) else (q == 16817479)))) else (if q < 16892156 then (if q < 16859287 then (q == 16842538) else (q == 16859287)) else (if q < 16906816 then (q == 16892156) else (if q < 16908905 then (q == 16906816) else (q == 16908905)))))))) else (if q < 17565014 then (if q < 17259928 then (if q < 17081085 then (if q < 17057791 then (if q < 16993547 then (if q < 16976798 then (q == 16946148) else (q == 16976798)) else (if q < 16994224 then (q == 16993547) else (q == 16994224))) else (if q < 17067136 then (if q < 17058468 then (q == 17057791) else (q == 17058468)) else (if q < 17071125 then (q == 17067136) else (if q < 17075217 then (q == 17071125) else (q == 17075217))))) else (if q < 17151888 then (if q < 17101697 then (if q < 17097834 then (q == 17081085) else (q == 17097834)) else (if q < 17118051 then (q == 17101697) else (if q < 17127396 then (q == 17118051) else (q == 17127396)))) else (if q < 17192728 then (if q < 17189562 then (q == 17151888) else (q == 17189562)) else (if q < 17209477 then (q == 17192728) else (if q < 17212089 then (q == 17209477) else (q == 17212089)))))) else (if q < 17414131 then (if q < 17336553 then (if q < 17276677 then (if q < 17276293 then (q == 17259928) else (q == 17276293)) else (if q < 17301205 then (q == 17276677) else (q == 17301205))) else (if q < 17361465 then (if q < 17353871 then (q == 17336553) else (q == 17353871)) else (if q < 17400797 then (q == 17361465) else (if q < 17411614 then (q == 17400797) else (q == 17411614))))) else (if q < 17525869 then (if q < 17502665 then (if q < 17492223 then (q == 17414131) else (q == 17492223)) else (if q < 17518703 then (q == 17502665) else (if q < 17520091 then (q == 17518703) else (q == 17520091)))) else (if q < 17542618 then (if q < 17536445 then (q == 17525869) else (q == 17536445)) else (if q < 17552483 then (q == 17542618) else (if q < 17562925 then (q == 17552483) else (q == 17562925))))))) else (if q < 17958536 then (if q < 17825364 then (if q < 17693683 then (if q < 17654351 then (if q < 17616207 then (q == 17565014) else (q == 17616207)) else (if q < 17676467 then (q == 17654351) else (q == 17676467))) else (if q < 17731326 then (if q < 17727234 then (q == 17693683) else (q == 17727234)) else (if q < 17753943 then (q == 17731326) else (if q < 17783556 then (q == 17753943) else (q == 17783556))))) else (if q < 17885624 then (if q < 17862420 then (if q < 17845671 then (q == 17825364) else (q == 17845671)) else (if q < 17865586 then (q == 17862420) else (if q < 17868198 then (q == 17865586) else (q == 17868198)))) else (if q < 17937097 then (if q < 17919204 then (q == 17885624) else (q == 17919204)) else (if q < 17940641 then (q == 17937097) else (if q < 17957314 then (q == 17940641) else (q == 17957314)))))) else (if q < 18110222 then (if q < 18009980 then (if q < 17974063 then (if q < 17959624 then (q == 17958536) else (q == 17959624)) else (if q < 17997357 then (q == 17974063) else (q == 17997357))) else (if q < 18026729 then (if q < 18019884 then (q == 18009980) else (q == 18019884)) else (if q < 18093473 then (q == 18026729) else (if q < 18109000 then (q == 18093473) else (q == 18109000))))) else (if q < 18161666 then (if q < 18114085 then (if q < 18111612 then (q == 18110222) else (q == 18111612)) else (if q < 18128361 then (q == 18114085) else (if q < 18148332 then (q == 18128361) else (q == 18148332)))) else (if q < 18176200 then (if q < 18164276 then (q == 18161666) else (q == 18164276)) else (if q < 18198727 then (q == 18176200) else (if q < 18201950 then (q == 18198727) else (q == 18201950))))))))))) else (if q < 24901461 then (if q < 21242440 then (if q < 19636292 then (if q < 18874808 then (if q < 18545751 then (if q < 18424002 then (if q < 18289065 then (if q < 18283980 then (if q < 18272316 then (q == 18236401) else (q == 18272316)) else (if q < 18286592 then (q == 18283980) else (q == 18286592))) else (if q < 18310460 then (if q < 18302630 then (q == 18289065) else (q == 18302630)) else (if q < 18371338 then (q == 18310460) else (if q < 18388087 then (q == 18371338) else (q == 18388087))))) else (if q < 18502522 then (if q < 18442141 then (if q < 18438278 then (q == 18424002) else (q == 18438278)) else (if q < 18481473 then (q == 18442141) else (q == 18481473))) else (if q < 18529002 then (if q < 18515053 then (q == 18502522) else (q == 18515053)) else (if q < 18531091 then (q == 18529002) else (if q < 18532479 then (q == 18531091) else (q == 18532479)))))) else (if q < 18670833 then (if q < 18609955 then (if q < 18593206 then (if q < 18575313 then (q == 18545751) else (q == 18575313)) else (if q < 18596750 then (q == 18593206) else (q == 18596750))) else (if q < 18617121 then (if q < 18615733 then (q == 18609955) else (q == 18615733)) else (if q < 18633159 then (q == 18617121) else (if q < 18666739 then (q == 18633159) else (q == 18666739))))) else (if q < 18828497 then (if q < 18724210 then (if q < 18706071 then (q == 18670833) else (q == 18706071)) else (if q < 18766331 then (q == 18724210) else (if q < 18784470 then (q == 18766331) else (q == 18784470)))) else (if q < 18858059 then (if q < 18833051 then (q == 18828497) else (q == 18833051)) else (if q < 18859147 then (q == 18858059) else (if q < 18859531 then (q == 18859147) else (q == 18859531))))))) else (if q < 19293286 then (if q < 19094387 then (if q < 18983936 then (if q < 18940140 then (if q < 18875896 then (q == 18874808) else (q == 18875896)) else (if q < 18949485 then (q == 18940140) else (q == 18949485))) else (if q < 19009745 then (if q < 19000400 then (q == 18983936) else (q == 19000400)) else (if q < 19034127 then (q == 19009745) else (if q < 19044196 then (q == 19034127) else (q == 19044196))))) else (if q < 19175380 then (if q < 19142277 then (if q < 19141600 then (q == 19094387) else (q == 19141600)) else (if q < 19158631 then (q == 19142277) else (if q < 19159026 then (q == 19158631) else (q == 19159026)))) else (if q < 19201860 then (if q < 19188588 then (q == 19175380) else (q == 19188588)) else (if q < 19250057 then (q == 19201860) else (if q < 19276537 then (q == 19250057) else (q == 19276537)))))) else (if q < 19532005 then (if q < 19385014 then (if q < 19322848 then (if q < 19310317 then (q == 19293286) else (q == 19310317)) else (if q < 19326942 then (q == 19322848) else (q == 19326942))) else (if q < 19445274 then (if q < 19418794 then (q == 19385014) else (q == 19418794)) else (if q < 19484606 then (q == 19445274) else (if q < 19489160 then (q == 19484606) else (q == 19489160))))) else (if q < 19596249 then (if q < 19558139 then (if q < 19541390 then (q == 19532005) else (q == 19541390)) else (if q < 19576032 then (q == 19558139) else (if q < 19583198 then (q == 19576032) else (q == 19583198)))) else (if q < 19609583 then (if q < 19605594 then (q == 19596249) else (q == 19605594)) else (if q < 19620254 then (q == 19609583) else (if q < 19622343 then (q == 19620254) else (q == 19622343)))))))) else (if q < 20397402 then (if q < 20060464 then (if q < 19886195 then (if q < 19750547 then (if q < 19731897 then (if q < 19643458 then (q == 19636292) else (q == 19643458)) else (if q < 19747935 then (q == 19731897) else (q == 19747935))) else (if q < 19815135 then (if q < 19784563 then (q == 19750547) else (q == 19784563)) else (if q < 19840885 then (q == 19815135) else (if q < 19871919 then (q == 19840885) else (q == 19871919))))) else (if q < 19949395 then (if q < 19922915 then (if q < 19906166 then (q == 19886195) else (q == 19906166)) else (if q < 19925527 then (q == 19922915) else (q == 19925527))) else (if q < 20014643 then (if q < 20010273 then (q == 19949395) else (q == 20010273)) else (if q < 20041123 then (q == 20014643) else (if q < 20057872 then (q == 20041123) else (q == 20057872)))))) else (if q < 20171414 then (if q < 20118750 then (if q < 20077213 then (if q < 20074903 then (q == 20060464) else (q == 20074903)) else (if q < 20081076 then (q == 20077213) else (q == 20081076))) else (if q < 20154665 then (if q < 20153988 then (q == 20118750) else (q == 20153988)) else (if q < 20166329 then (q == 20154665) else (if q < 20168941 then (q == 20166329) else (q == 20168941))))) else (if q < 20256056 then (if q < 20214248 then (if q < 20192809 then (q == 20171414) else (q == 20192809)) else (if q < 20232141 then (q == 20214248) else (if q < 20239307 then (q == 20232141) else (q == 20239307)))) else (if q < 20305674 then (if q < 20288925 then (q == 20256056) else (q == 20288925)) else (if q < 20367789 then (q == 20305674) else (if q < 20390993 then (q == 20367789) else (q == 20390993))))))) else (if q < 20825050 then (if q < 20588420 then (if q < 20496994 then (if q < 20457662 then (if q < 20428667 then (q == 20397402) else (q == 20428667)) else (if q < 20482044 then (q == 20457662) else (q == 20482044))) else (if q < 20499470 then (if q < 20498082 then (q == 20496994) else (q == 20498082)) else (if q < 20542304 then (q == 20499470) else (if q < 20586331 then (q == 20542304) else (q == 20586331))))) else (if q < 20697974 then (if q < 20633730 then (if q < 20632642 then (q == 20588420) else (q == 20632642)) else (if q < 20648680 then (q == 20633730) else (if q < 20673062 then (q == 20648680) else (q == 20673062)))) else (if q < 20758234 then (if q < 20733322 then (q == 20697974) else (q == 20733322)) else (if q < 20774859 then (q == 20758234) else (if q < 20822438 then (q == 20774859) else (q == 20822438)))))) else (if q < 21023949 then (if q < 20916476 then (if q < 20841799 then (if q < 20827523 then (q == 20825050) else (q == 20827523)) else (if q < 20866285 then (q == 20841799) else (q == 20866285))) else (if q < 20926545 then (if q < 20916860 then (q == 20916476) else (q == 20916860)) else (if q < 20961783 then (q == 20926545) else (if q < 20976736 then (q == 20961783) else (q == 20976736))))) else (if q < 21084209 then (if q < 21053511 then (if q < 21040980 then (q == 21023949) else (q == 21040980)) else (if q < 21057729 then (q == 21053511) else (if q < 21070260 then (q == 21057729) else (q == 21070260)))) else (if q < 21101525 then (if q < 21084776 then (q == 21084209) else (q == 21084776)) else (if q < 21155579 then (q == 21101525) else (if q < 21205197 then (q == 21155579) else (q == 21205197))))))))) else (if q < 22928774 then (if q < 22098452 then (if q < 21598719 then (if q < 21394126 then (if q < 21333866 then (if q < 21259189 then (if q < 21244529 then (q == 21242440) else (q == 21244529)) else (if q < 21289839 then (q == 21259189) else (q == 21289839))) else (if q < 21370832 then (if q < 21354083 then (q == 21333866) else (q == 21354083)) else (if q < 21371509 then (q == 21370832) else (if q < 21380177 then (q == 21371509) else (q == 21380177))))) else (if q < 21522394 then (if q < 21505769 then (if q < 21502603 then (q == 21394126) else (q == 21502603)) else (if q < 21508381 then (q == 21505769) else (q == 21508381))) else (if q < 21572585 then (if q < 21525130 then (q == 21522394) else (q == 21525130)) else (if q < 21572969 then (q == 21572585) else (if q < 21589334 then (q == 21572969) else (q == 21589334)))))) else (if q < 21815706 then (if q < 21680058 then (if q < 21653578 then (if q < 21614246 then (q == 21598719) else (q == 21614246)) else (if q < 21666912 then (q == 21653578) else (q == 21666912))) else (if q < 21788515 then (if q < 21713838 then (q == 21680058) else (q == 21713838)) else (if q < 21805264 then (q == 21788515) else (if q < 21807876 then (q == 21805264) else (q == 21807876))))) else (if q < 21989975 then (if q < 21838910 then (if q < 21831744 then (q == 21815706) else (q == 21831744)) else (if q < 21876584 then (q == 21838910) else (if q < 21929248 then (q == 21876584) else (q == 21929248)))) else (if q < 22036337 then (if q < 22006724 then (q == 21989975) else (q == 22006724)) else (if q < 22067602 then (q == 22036337) else (if q < 22096597 then (q == 22067602) else (q == 22096597))))))) else (if q < 22514991 then (if q < 22270355 then (if q < 22158712 then (if q < 22121656 then (if q < 22120979 then (q == 22098452) else (q == 22120979)) else (if q < 22138405 then (q == 22121656) else (q == 22138405))) else (if q < 22250138 then (if q < 22181239 then (q == 22158712) else (q == 22181239)) else (if q < 22254828 then (q == 22250138) else (if q < 22255916 then (q == 22254828) else (q == 22255916))))) else (if q < 22364393 then (if q < 22272665 then (if q < 22271577 then (q == 22270355) else (q == 22271577)) else (if q < 22323021 then (q == 22272665) else (if q < 22346254 then (q == 22323021) else (q == 22346254)))) else (if q < 22424653 then (if q < 22406514 then (q == 22364393) else (q == 22406514)) else (if q < 22461373 then (q == 22424653) else (if q < 22463985 then (q == 22461373) else (q == 22463985)))))) else (if q < 22692446 then (if q < 22585357 then (if q < 22549442 then (if q < 22532693 then (q == 22514991) else (q == 22532693)) else (if q < 22555411 then (q == 22549442) else (q == 22555411))) else (if q < 22615671 then (if q < 22599633 then (q == 22585357) else (q == 22599633)) else (if q < 22624119 then (q == 22615671) else (if q < 22684379 then (q == 22624119) else (q == 22684379))))) else (if q < 22828094 then (if q < 22781783 then (if q < 22723711 then (q == 22692446) else (q == 22723711)) else (if q < 22794514 then (q == 22781783) else (if q < 22815563 then (q == 22794514) else (q == 22815563)))) else (if q < 22842043 then (if q < 22832188 then (q == 22828094) else (q == 22832188)) else (if q < 22844132 then (q == 22842043) else (if q < 22906247 then (q == 22844132) else (q == 22906247)))))))) else (if q < 23896239 then (if q < 23347168 then (if q < 23124789 then (if q < 23002363 then (if q < 22967125 then (if q < 22966448 then (q == 22928774) else (q == 22966448)) else (if q < 22983874 then (q == 22967125) else (q == 22983874))) else (if q < 23020502 then (if q < 23019112 then (q == 23002363) else (q == 23019112)) else (if q < 23037251 then (q == 23020502) else (if q < 23110840 then (q == 23037251) else (q == 23110840))))) else (if q < 23236432 then (if q < 23171100 then (if q < 23141538 then (q == 23124789) else (q == 23141538)) else (if q < 23172188 then (q == 23171100) else (if q < 23211520 then (q == 23172188) else (q == 23211520)))) else (if q < 23262526 then (if q < 23253181 then (q == 23236432) else (q == 23253181)) else (if q < 23280228 then (q == 23262526) else (if q < 23296977 then (q == 23280228) else (q == 23296977)))))) else (if q < 23579723 then (if q < 23455318 then (if q < 23437892 then (if q < 23411412 then (q == 23347168) else (q == 23411412)) else (if q < 23454641 then (q == 23437892) else (q == 23454641))) else (if q < 23515519 then (if q < 23471672 then (q == 23455318) else (q == 23471672)) else (if q < 23563098 then (q == 23515519) else (if q < 23565710 then (q == 23563098) else (q == 23565710))))) else (if q < 23794171 then (if q < 23639983 then (if q < 23589578 then (q == 23579723) else (q == 23589578)) else (if q < 23698055 then (q == 23639983) else (if q < 23737387 then (q == 23698055) else (q == 23737387)))) else (if q < 23854431 then (if q < 23797647 then (q == 23794171) else (q == 23797647)) else (if q < 23872324 then (q == 23854431) else (if q < 23889073 then (q == 23872324) else (q == 23889073))))))) else (if q < 24450280 then (if q < 24221819 then (if q < 24063588 then (if q < 23918635 then (if q < 23909290 then (q == 23896239) else (q == 23909290)) else (if q < 24003328 then (q == 23918635) else (q == 24003328))) else (if q < 24153926 then (if q < 24137177 then (q == 24063588) else (q == 24137177)) else (if q < 24171628 then (q == 24153926) else (if q < 24219207 then (q == 24171628) else (q == 24219207))))) else (if q < 24327684 then (if q < 24263054 then (if q < 24238568 then (q == 24221819) else (q == 24238568)) else (if q < 24313245 then (q == 24263054) else (if q < 24323314 then (q == 24313245) else (q == 24323314)))) else (if q < 24373505 then (if q < 24354164 then (q == 24327684) else (q == 24354164)) else (if q < 24415042 then (q == 24373505) else (if q < 24431791 then (q == 24415042) else (q == 24431791)))))) else (if q < 24659437 then (if q < 24545182 then (if q < 24467706 then (if q < 24467029 then (q == 24450280) else (q == 24467029)) else (if q < 24481982 then (q == 24467706) else (q == 24481982))) else (if q < 24590022 then (if q < 24552348 then (q == 24545182) else (q == 24552348)) else (if q < 24601966 then (q == 24590022) else (if q < 24606060 then (q == 24601966) else (q == 24606060))))) else (if q < 24810035 then (if q < 24741708 then (if q < 24710443 then (q == 24659437) else (q == 24710443)) else (if q < 24749775 then (q == 24741708) else (if q < 24795085 then (q == 24749775) else (q == 24795085)))) else (if q < 24848797 then (if q < 24811123 then (q == 24810035) else (q == 24811123)) else (if q < 24884712 then (q == 24848797) else (if q < 24899372 then (q == 24884712) else (q == 24899372)))))))))) else (if q < 30785412 then (if q < 27377570 then (if q < 26189625 then (if q < 25397817 then (if q < 25162577 then (if q < 25011015 then (if q < 24969354 then (if q < 24919163 then (q == 24901461) else (q == 24919163)) else (if q < 24986103 then (q == 24969354) else (q == 24986103))) else (if q < 25077831 then (if q < 25027640 then (q == 25011015) else (q == 25027640)) else (if q < 25087900 then (q == 25077831) else (if q < 25138091 then (q == 25087900) else (q == 25138091))))) else (if q < 25320241 then (if q < 25229517 then (if q < 25179326 then (q == 25162577) else (q == 25179326)) else (if q < 25293761 then (q == 25229517) else (q == 25293761))) else (if q < 25337557 then (if q < 25336990 then (q == 25320241) else (q == 25336990)) else (if q < 25354021 then (q == 25337557) else (if q < 25366552 then (q == 25354021) else (q == 25366552)))))) else (if q < 25835435 then (if q < 25557570 then (if q < 25504906 then (if q < 25495221 then (q == 25397817) else (q == 25495221)) else (if q < 25555481 then (q == 25504906) else (q == 25555481))) else (if q < 25667124 then (if q < 25646907 then (q == 25557570) else (q == 25646907)) else (if q < 25761162 then (q == 25667124) else (if q < 25821422 then (q == 25761162) else (q == 25821422))))) else (if q < 25993099 then (if q < 25911760 then (if q < 25885626 then (q == 25835435) else (q == 25885626)) else (if q < 25949870 then (q == 25911760) else (if q < 25966619 then (q == 25949870) else (q == 25966619)))) else (if q < 26101556 then (if q < 26053977 then (q == 25993099) else (q == 26053977)) else (if q < 26104168 then (q == 26101556) else (if q < 26120917 then (q == 26104168) else (q == 26120917))))))) else (if q < 26777026 then (if q < 26434020 then (if q < 26349378 then (if q < 26303016 then (if q < 26228957 then (q == 26189625) else (q == 26228957)) else (if q < 26332629 then (q == 26303016) else (q == 26332629))) else (if q < 26380643 then (if q < 26363894 then (q == 26349378) else (q == 26363894)) else (if q < 26411493 then (q == 26380643) else (if q < 26417271 then (q == 26411493) else (q == 26417271))))) else (if q < 26568957 then (if q < 26472371 then (if q < 26434697 then (q == 26434020) else (q == 26434697)) else (if q < 26507609 then (q == 26472371) else (if q < 26567869 then (q == 26507609) else (q == 26567869)))) else (if q < 26659295 then (if q < 26606631 then (q == 26568957) else (q == 26606631)) else (if q < 26677434 then (q == 26659295) else (if q < 26716766 then (q == 26677434) else (q == 26716766)))))) else (if q < 27036752 then (if q < 26851703 then (if q < 26801512 then (if q < 26785474 then (q == 26777026) else (q == 26785474)) else (if q < 26845734 then (q == 26801512) else (q == 26845734))) else (if q < 26937160 then (if q < 26868452 then (q == 26851703) else (q == 26868452)) else (if q < 26976492 then (q == 26937160) else (if q < 27005487 then (q == 26976492) else (q == 27005487))))) else (if q < 27262740 then (if q < 27128480 then (if q < 27094824 then (q == 27036752) else (q == 27094824)) else (if q < 27145229 then (q == 27128480) else (if q < 27219906 then (q == 27145229) else (q == 27219906)))) else (if q < 27280166 then (if q < 27279489 then (q == 27262740) else (q == 27279489)) else (if q < 27315404 then (q == 27280166) else (if q < 27333543 then (q == 27315404) else (q == 27333543)))))))) else (if q < 28903063 then (if q < 28185365 then (if q < 27811811 then (if q < 27549473 then (if q < 27437830 then (if q < 27423881 then (q == 27377570) else (q == 27423881)) else (if q < 27524561 then (q == 27437830) else (q == 27524561))) else (if q < 27593269 then (if q < 27562235 then (q == 27549473) else (q == 27562235)) else (if q < 27724453 then (q == 27593269) else (if q < 27750933 then (q == 27724453) else (q == 27750933))))) else (if q < 27892764 then (if q < 27876015 then (if q < 27828560 then (q == 27811811) else (q == 27828560)) else (if q < 27878751 then (q == 27876015) else (q == 27878751))) else (if q < 28050428 then (if q < 28033679 then (q == 27892764) else (q == 28033679)) else (if q < 28107212 then (q == 28050428) else (if q < 28111306 then (q == 28107212) else (q == 28111306)))))) else (if q < 28534860 then (if q < 28389958 then (if q < 28299620 then (if q < 28245566 then (q == 28185365) else (q == 28245566)) else (if q < 28316369 then (q == 28299620) else (q == 28316369))) else (if q < 28450218 then (if q < 28424409 then (q == 28389958) else (q == 28424409)) else (if q < 28474600 then (q == 28450218) else (if q < 28484669 then (q == 28474600) else (q == 28484669))))) else (if q < 28728083 then (if q < 28576095 then (if q < 28559346 then (q == 28534860) else (q == 28559346)) else (if q < 28626286 then (q == 28576095) else (if q < 28667823 then (q == 28626286) else (q == 28667823)))) else (if q < 28767415 then (if q < 28763321 then (q == 28728083) else (q == 28763321)) else (if q < 28858841 then (q == 28767415) else (if q < 28901675 then (q == 28858841) else (q == 28901675))))))) else (if q < 29650598 then (if q < 29232204 then (if q < 29046067 then (if q < 28972478 then (if q < 28919101 then (q == 28903063) else (q == 28919101)) else (if q < 29010152 then (q == 28972478) else (q == 29010152))) else (if q < 29145089 then (if q < 29062816 then (q == 29046067) else (q == 29062816)) else (if q < 29161838 then (q == 29145089) else (if q < 29197753 then (q == 29161838) else (q == 29197753))))) else (if q < 29390872 then (if q < 29320069 then (if q < 29282395 then (q == 29232204) else (q == 29282395)) else (if q < 29323932 then (q == 29320069) else (if q < 29340681 then (q == 29323932) else (q == 29340681)))) else (if q < 29514950 then (if q < 29475618 then (q == 29390872) else (q == 29475618)) else (if q < 29606802 then (q == 29514950) else (if q < 29633282 then (q == 29606802) else (q == 29633282)))))) else (if q < 30367018 then (if q < 29869140 then (if q < 29808262 then (if q < 29757687 then (q == 29650598) else (q == 29757687)) else (if q < 29817947 then (q == 29808262) else (q == 29817947))) else (if q < 30262911 then (if q < 30074203 then (q == 29869140) else (q == 30074203)) else (if q < 30306758 then (q == 30262911) else (if q < 30356949 then (q == 30306758) else (q == 30356949))))) else (if q < 30645670 then (if q < 30525249 then (if q < 30417209 then (q == 30367018) else (q == 30417209)) else (if q < 30541998 then (q == 30525249) else (if q < 30616675 then (q == 30541998) else (q == 30616675)))) else (if q < 30730312 then (if q < 30676935 then (q == 30645670) else (q == 30676935)) else (if q < 30767986 then (q == 30730312) else (if q < 30784024 then (q == 30767986) else (q == 30784024))))))))) else (if q < 35585825 then (if q < 32872387 then (if q < 31690611 then (if q < 31164744 then (if q < 30962867 then (if q < 30919672 then (if q < 30820650 then (q == 30785412) else (q == 30820650)) else (if q < 30959004 then (q == 30919672) else (q == 30959004))) else (if q < 31029807 then (if q < 31013058 then (q == 30962867) else (q == 31013058)) else (if q < 31098515 then (q == 31029807) else (if q < 31114553 then (q == 31098515) else (q == 31114553))))) else (if q < 31381261 then (if q < 31272784 then (if q < 31202418 then (q == 31164744) else (q == 31202418)) else (if q < 31289533 then (q == 31272784) else (q == 31289533))) else (if q < 31515521 then (if q < 31441521 then (q == 31381261) else (q == 31441521)) else (if q < 31532947 then (q == 31515521) else (if q < 31575781 then (q == 31532947) else (q == 31575781)))))) else (if q < 32424347 then (if q < 32124852 then (if q < 31875276 then (if q < 31858527 then (q == 31690611) else (q == 31858527)) else (if q < 32064592 then (q == 31875276) else (q == 32064592))) else (if q < 32346720 then (if q < 32189056 then (q == 32124852) else (q == 32189056)) else (if q < 32406921 then (q == 32346720) else (if q < 32407598 then (q == 32406921) else (q == 32407598))))) else (if q < 32702999 then (if q < 32558607 then (if q < 32541858 then (q == 32424347) else (q == 32541858)) else (if q < 32612661 then (q == 32558607) else (if q < 32650335 then (q == 32612661) else (q == 32650335)))) else (if q < 32737450 then (if q < 32720701 then (q == 32702999) else (q == 32720701)) else (if q < 32787641 then (q == 32737450) else (if q < 32841353 then (q == 32787641) else (q == 32841353))))))) else (if q < 34182181 then (if q < 33323193 then (if q < 33154456 then (if q < 33020196 then (if q < 32980864 then (q == 32872387) else (q == 32980864)) else (if q < 33080456 then (q == 33020196) else (q == 33080456))) else (if q < 33171882 then (if q < 33155133 then (q == 33154456) else (q == 33155133)) else (if q < 33214716 then (q == 33171882) else (if q < 33306444 then (q == 33214716) else (q == 33306444))))) else (if q < 33633110 then (if q < 33397870 then (if q < 33359108 then (q == 33323193) else (q == 33359108)) else (if q < 33458130 then (q == 33397870) else (if q < 33497462 then (q == 33458130) else (q == 33497462)))) else (if q < 33827991 then (if q < 33636973 then (q == 33633110) else (q == 33636973)) else (if q < 34053979 then (q == 33827991) else (if q < 34070728 then (q == 34053979) else (q == 34070728)))))) else (if q < 34945379 then (if q < 34619799 then (if q < 34599187 then (if q < 34289270 then (q == 34182181) else (q == 34289270)) else (if q < 34603050 then (q == 34599187) else (q == 34603050))) else (if q < 34778030 then (if q < 34669990 then (q == 34619799) else (q == 34669990)) else (if q < 34838290 then (q == 34778030) else (if q < 34929716 then (q == 34838290) else (q == 34929716))))) else (if q < 35272045 then (if q < 35081027 then (if q < 35036805 then (q == 34945379) else (q == 35036805)) else (if q < 35097065 then (q == 35081027) else (if q < 35255296 then (q == 35097065) else (q == 35255296)))) else (if q < 35326099 then (if q < 35275908 then (q == 35272045) else (q == 35275908)) else (if q < 35363773 then (q == 35326099) else (if q < 35515459 then (q == 35363773) else (q == 35515459)))))))) else (if q < 39333097 then (if q < 37316488 then (if q < 36703213 then (if q < 36047104 then (if q < 35694302 then (if q < 35692914 then (q == 35585825) else (q == 35692914)) else (if q < 35828562 then (q == 35694302) else (q == 35828562))) else (if q < 36171568 then (if q < 36111308 then (q == 36047104) else (q == 36111308)) else (if q < 36377633 then (q == 36171568) else (if q < 36660379 then (q == 36377633) else (q == 36660379))))) else (if q < 36963376 then (if q < 36720639 then (if q < 36719962 then (q == 36703213) else (q == 36719962)) else (if q < 36794639 then (q == 36720639) else (if q < 36854899 then (q == 36794639) else (q == 36854899)))) else (if q < 37033742 then (if q < 37002708 then (q == 36963376) else (q == 37002708)) else (if q < 37137645 then (q == 37033742) else (if q < 37154394 then (q == 37137645) else (q == 37154394)))))) else (if q < 37810503 then (if q < 37468174 then (if q < 37450748 then (if q < 37333237 then (q == 37316488) else (q == 37333237)) else (if q < 37467497 then (q == 37450748) else (q == 37467497))) else (if q < 37619485 then (if q < 37559225 then (q == 37468174) else (q == 37559225)) else (if q < 37710911 then (q == 37619485) else (if q < 37750243 then (q == 37710911) else (q == 37750243))))) else (if q < 38912228 then (if q < 38585562 then (if q < 38367020 then (q == 37810503) else (q == 38367020)) else (if q < 38602311 then (q == 38585562) else (if q < 38760542 then (q == 38602311) else (q == 38760542)))) else (if q < 39091071 then (if q < 38916091 then (q == 38912228) else (q == 38916091)) else (if q < 39198160 then (q == 39091071) else (if q < 39258420 then (q == 39198160) else (q == 39258420))))))) else (if q < 41872266 then (if q < 40955994 then (if q < 39676814 then (if q < 39508077 then (if q < 39349846 then (q == 39333097) else (q == 39349846)) else (if q < 39568337 then (q == 39508077) else (q == 39568337))) else (if q < 40360145 then (if q < 40005955 then (q == 39676814) else (q == 40005955)) else (if q < 40424349 then (q == 40360145) else (if q < 40642891 then (q == 40424349) else (q == 40642891))))) else (if q < 41315749 then (if q < 41016254 then (if q < 40973420 then (q == 40955994) else (q == 40973420)) else (if q < 41107680 then (q == 41016254) else (if q < 41299000 then (q == 41107680) else (q == 41299000)))) else (if q < 41450686 then (if q < 41390426 then (q == 41315749) else (q == 41390426)) else (if q < 41629529 then (q == 41450686) else (if q < 41763789 then (q == 41629529) else (q == 41763789)))))) else (if q < 43821118 then (if q < 42898603 then (if q < 42063284 then (if q < 42046535 then (q == 41872266) else (q == 42046535)) else (if q < 42838343 then (q == 42063284) else (q == 42838343))) else (if q < 43494452 then (if q < 43073583 then (q == 42898603) else (q == 43073583)) else (if q < 43511201 then (q == 43494452) else (if q < 43646138 then (q == 43511201) else (q == 43646138))))) else (if q < 45703467 then (if q < 45269035 then (if q < 44955932 then (q == 43821118) else (q == 44955932)) else (if q < 45551781 then (q == 45269035) else (if q < 45612041 then (q == 45551781) else (q == 45612041)))) else (if q < 47151384 then (if q < 46359576 then (q == 45703467) else (q == 46359576)) else (if q < 47807493 then (q == 47151384) else (if q < 49864822 then (q == 47807493) else (q == 49864822))))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5Chunk0 : scan (rejectedDemand queries 142357548 9341408 hit5) (upCost.drop 1) 5 69184368 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5Chunk1 : scan (rejectedDemand queries 142357548 9341408 hit5) (upCost.drop 1) 4 66702187 2482181 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 142357548 9341408 hit5) (upCost.drop 0) 5 69184368 0 = false := by
  change scan (rejectedDemand queries 142357548 9341408 hit5) (2482181 :: upCost.drop 1) 5 69184368 0 = false
  exact scan_reassemble (rejectedDemand queries 142357548 9341408 hit5) 2482181 (upCost.drop 1) 5 69184368 0
    (by decide) (by decide) up5Chunk0 up5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 32) 3 49864822 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 32) 2 35892941 13971881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 31) 3 49864822 0 = false := by
  change scan (hit5) (13971881 :: downCost.drop 32) 3 49864822 0 = false
  exact scan_reassemble (hit5) 13971881 (downCost.drop 32) 3 49864822 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 31) 2 35914860 13949962 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 30) 3 49864822 0 = false := by
  change scan (hit5) (13949962 :: downCost.drop 31) 3 49864822 0 = false
  exact scan_reassemble (hit5) 13949962 (downCost.drop 31) 3 49864822 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 30) 2 35927304 13937518 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 29) 3 49864822 0 = false := by
  change scan (hit5) (13937518 :: downCost.drop 30) 3 49864822 0 = false
  exact scan_reassemble (hit5) 13937518 (downCost.drop 30) 3 49864822 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 29) 2 35971270 13893552 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 28) 3 49864822 0 = false := by
  change scan (hit5) (13893552 :: downCost.drop 29) 3 49864822 0 = false
  exact scan_reassemble (hit5) 13893552 (downCost.drop 29) 3 49864822 0
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 28) 2 36006721 13858101 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 27) 3 49864822 0 = false := by
  change scan (hit5) (13858101 :: downCost.drop 28) 3 49864822 0 = false
  exact scan_reassemble (hit5) 13858101 (downCost.drop 28) 3 49864822 0
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 27) 2 36070404 13794418 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 26) 3 49864822 0 = false := by
  change scan (hit5) (13794418 :: downCost.drop 27) 3 49864822 0 = false
  exact scan_reassemble (hit5) 13794418 (downCost.drop 27) 3 49864822 0
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 26) 2 36177850 13686972 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 25) 3 49864822 0 = false := by
  change scan (hit5) (13686972 :: downCost.drop 26) 3 49864822 0 = false
  exact scan_reassemble (hit5) 13686972 (downCost.drop 26) 3 49864822 0
    (by decide) (by decide) down5Chunk12 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 25) 2 36242563 13622259 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 24) 3 49864822 0 = false := by
  change scan (hit5) (13622259 :: downCost.drop 25) 3 49864822 0 = false
  exact scan_reassemble (hit5) 13622259 (downCost.drop 25) 3 49864822 0
    (by decide) (by decide) down5Chunk14 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 24) 2 36277940 13586882 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 23) 3 49864822 0 = false := by
  change scan (hit5) (13586882 :: downCost.drop 24) 3 49864822 0 = false
  exact scan_reassemble (hit5) 13586882 (downCost.drop 24) 3 49864822 0
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 23) 2 36355143 13509679 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 22) 3 49864822 0 = false := by
  change scan (hit5) (13509679 :: downCost.drop 23) 3 49864822 0 = false
  exact scan_reassemble (hit5) 13509679 (downCost.drop 23) 3 49864822 0
    (by decide) (by decide) down5Chunk18 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 22) 2 36397137 13467685 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 21) 3 49864822 0 = false := by
  change scan (hit5) (13467685 :: downCost.drop 22) 3 49864822 0 = false
  exact scan_reassemble (hit5) 13467685 (downCost.drop 22) 3 49864822 0
    (by decide) (by decide) down5Chunk20 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 21) 2 36488342 13376480 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 20) 3 49864822 0 = false := by
  change scan (hit5) (13376480 :: downCost.drop 21) 3 49864822 0 = false
  exact scan_reassemble (hit5) 13376480 (downCost.drop 21) 3 49864822 0
    (by decide) (by decide) down5Chunk22 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 20) 2 36892914 12971908 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 19) 3 49864822 0 = false := by
  change scan (hit5) (12971908 :: downCost.drop 20) 3 49864822 0 = false
  exact scan_reassemble (hit5) 12971908 (downCost.drop 20) 3 49864822 0
    (by decide) (by decide) down5Chunk24 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 19) 2 37036061 12828761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 18) 3 49864822 0 = false := by
  change scan (hit5) (12828761 :: downCost.drop 19) 3 49864822 0 = false
  exact scan_reassemble (hit5) 12828761 (downCost.drop 19) 3 49864822 0
    (by decide) (by decide) down5Chunk26 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 18) 2 37276792 12588030 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 17) 3 49864822 0 = false := by
  change scan (hit5) (12588030 :: downCost.drop 18) 3 49864822 0 = false
  exact scan_reassemble (hit5) 12588030 (downCost.drop 18) 3 49864822 0
    (by decide) (by decide) down5Chunk28 down5Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 17) 2 37364399 12500423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan (hit5) (downCost.drop 16) 3 49864822 0 = false := by
  change scan (hit5) (12500423 :: downCost.drop 17) 3 49864822 0 = false
  exact scan_reassemble (hit5) 12500423 (downCost.drop 17) 3 49864822 0
    (by decide) (by decide) down5Chunk30 down5Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan (hit5) (downCost.drop 16) 2 37862663 12002159 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan (hit5) (downCost.drop 15) 3 49864822 0 = false := by
  change scan (hit5) (12002159 :: downCost.drop 16) 3 49864822 0 = false
  exact scan_reassemble (hit5) 12002159 (downCost.drop 16) 3 49864822 0
    (by decide) (by decide) down5Chunk32 down5Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan (hit5) (downCost.drop 15) 2 37975168 11889654 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan (hit5) (downCost.drop 14) 3 49864822 0 = false := by
  change scan (hit5) (11889654 :: downCost.drop 15) 3 49864822 0 = false
  exact scan_reassemble (hit5) 11889654 (downCost.drop 15) 3 49864822 0
    (by decide) (by decide) down5Chunk34 down5Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan (hit5) (downCost.drop 14) 2 38340533 11524289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan (hit5) (downCost.drop 13) 3 49864822 0 = false := by
  change scan (hit5) (11524289 :: downCost.drop 14) 3 49864822 0 = false
  exact scan_reassemble (hit5) 11524289 (downCost.drop 14) 3 49864822 0
    (by decide) (by decide) down5Chunk36 down5Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan (hit5) (downCost.drop 13) 2 38750277 11114545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan (hit5) (downCost.drop 12) 3 49864822 0 = false := by
  change scan (hit5) (11114545 :: downCost.drop 13) 3 49864822 0 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 13) 3 49864822 0
    (by decide) (by decide) down5Chunk38 down5Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan (hit5) (downCost.drop 13) 2 39049796 10815026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan (hit5) (downCost.drop 13) 1 27935251 21929571 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan (hit5) (downCost.drop 12) 2 39049796 10815026 = false := by
  change scan (hit5) (11114545 :: downCost.drop 13) 2 39049796 10815026 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 13) 2 39049796 10815026
    (by decide) (by decide) down5Chunk41 down5Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan (hit5) (downCost.drop 11) 3 49864822 0 = false := by
  change scan (hit5) (10815026 :: downCost.drop 12) 3 49864822 0 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 12) 3 49864822 0
    (by decide) (by decide) down5Chunk40 down5Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan (hit5) (downCost.drop 13) 2 39541249 10323573 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan (hit5) (downCost.drop 13) 1 28426704 21438118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan (hit5) (downCost.drop 12) 2 39541249 10323573 = false := by
  change scan (hit5) (11114545 :: downCost.drop 13) 2 39541249 10323573 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 13) 2 39541249 10323573
    (by decide) (by decide) down5Chunk45 down5Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan (hit5) (downCost.drop 12) 1 28726223 21138599 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan (hit5) (downCost.drop 11) 2 39541249 10323573 = false := by
  change scan (hit5) (10815026 :: downCost.drop 12) 2 39541249 10323573 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 12) 2 39541249 10323573
    (by decide) (by decide) down5Chunk47 down5Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan (hit5) (downCost.drop 10) 3 49864822 0 = false := by
  change scan (hit5) (10323573 :: downCost.drop 11) 3 49864822 0 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 11) 3 49864822 0
    (by decide) (by decide) down5Chunk44 down5Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan (hit5) (downCost.drop 13) 2 40086585 9778237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan (hit5) (downCost.drop 13) 1 28972040 20892782 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan (hit5) (downCost.drop 12) 2 40086585 9778237 = false := by
  change scan (hit5) (11114545 :: downCost.drop 13) 2 40086585 9778237 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 13) 2 40086585 9778237
    (by decide) (by decide) down5Chunk51 down5Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan (hit5) (downCost.drop 12) 1 29271559 20593263 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan (hit5) (downCost.drop 11) 2 40086585 9778237 = false := by
  change scan (hit5) (10815026 :: downCost.drop 12) 2 40086585 9778237 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 12) 2 40086585 9778237
    (by decide) (by decide) down5Chunk53 down5Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan (hit5) (downCost.drop 11) 1 29763012 20101810 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan (hit5) (downCost.drop 10) 2 40086585 9778237 = false := by
  change scan (hit5) (10323573 :: downCost.drop 11) 2 40086585 9778237 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 11) 2 40086585 9778237
    (by decide) (by decide) down5Chunk55 down5Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan (hit5) (downCost.drop 9) 3 49864822 0 = false := by
  change scan (hit5) (9778237 :: downCost.drop 10) 3 49864822 0 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 10) 3 49864822 0
    (by decide) (by decide) down5Chunk50 down5Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan (hit5) (downCost.drop 13) 2 40280991 9583831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan (hit5) (downCost.drop 13) 1 29166446 20698376 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan (hit5) (downCost.drop 12) 2 40280991 9583831 = false := by
  change scan (hit5) (11114545 :: downCost.drop 13) 2 40280991 9583831 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 13) 2 40280991 9583831
    (by decide) (by decide) down5Chunk59 down5Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan (hit5) (downCost.drop 12) 1 29465965 20398857 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan (hit5) (downCost.drop 11) 2 40280991 9583831 = false := by
  change scan (hit5) (10815026 :: downCost.drop 12) 2 40280991 9583831 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 12) 2 40280991 9583831
    (by decide) (by decide) down5Chunk61 down5Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan (hit5) (downCost.drop 11) 1 29957418 19907404 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan (hit5) (downCost.drop 10) 2 40280991 9583831 = false := by
  change scan (hit5) (10323573 :: downCost.drop 11) 2 40280991 9583831 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 11) 2 40280991 9583831
    (by decide) (by decide) down5Chunk63 down5Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan (hit5) (downCost.drop 10) 1 30502754 19362068 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan (hit5) (downCost.drop 9) 2 40280991 9583831 = false := by
  change scan (hit5) (9778237 :: downCost.drop 10) 2 40280991 9583831 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 10) 2 40280991 9583831
    (by decide) (by decide) down5Chunk65 down5Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan (hit5) (downCost.drop 8) 3 49864822 0 = false := by
  change scan (hit5) (9583831 :: downCost.drop 9) 3 49864822 0 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 9) 3 49864822 0
    (by decide) (by decide) down5Chunk58 down5Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan (hit5) (downCost.drop 13) 2 41354242 8510580 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan (hit5) (downCost.drop 13) 1 30239697 19625125 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan (hit5) (downCost.drop 12) 2 41354242 8510580 = false := by
  change scan (hit5) (11114545 :: downCost.drop 13) 2 41354242 8510580 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 13) 2 41354242 8510580
    (by decide) (by decide) down5Chunk69 down5Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan (hit5) (downCost.drop 12) 1 30539216 19325606 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan (hit5) (downCost.drop 11) 2 41354242 8510580 = false := by
  change scan (hit5) (10815026 :: downCost.drop 12) 2 41354242 8510580 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 12) 2 41354242 8510580
    (by decide) (by decide) down5Chunk71 down5Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan (hit5) (downCost.drop 11) 1 31030669 18834153 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan (hit5) (downCost.drop 10) 2 41354242 8510580 = false := by
  change scan (hit5) (10323573 :: downCost.drop 11) 2 41354242 8510580 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 11) 2 41354242 8510580
    (by decide) (by decide) down5Chunk73 down5Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan (hit5) (downCost.drop 10) 1 31576005 18288817 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan (hit5) (downCost.drop 9) 2 41354242 8510580 = false := by
  change scan (hit5) (9778237 :: downCost.drop 10) 2 41354242 8510580 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 10) 2 41354242 8510580
    (by decide) (by decide) down5Chunk75 down5Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan (hit5) (downCost.drop 9) 1 31770411 18094411 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan (hit5) (downCost.drop 8) 2 41354242 8510580 = false := by
  change scan (hit5) (9583831 :: downCost.drop 9) 2 41354242 8510580 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 9) 2 41354242 8510580
    (by decide) (by decide) down5Chunk77 down5Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan (hit5) (downCost.drop 7) 3 49864822 0 = false := by
  change scan (hit5) (8510580 :: downCost.drop 8) 3 49864822 0 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 8) 3 49864822 0
    (by decide) (by decide) down5Chunk68 down5Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan (hit5) (downCost.drop 13) 2 41590178 8274644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk82 : scan (hit5) (downCost.drop 13) 1 30475633 19389189 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk83 : scan (hit5) (downCost.drop 12) 2 41590178 8274644 = false := by
  change scan (hit5) (11114545 :: downCost.drop 13) 2 41590178 8274644 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 13) 2 41590178 8274644
    (by decide) (by decide) down5Chunk81 down5Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk84 : scan (hit5) (downCost.drop 12) 1 30775152 19089670 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk85 : scan (hit5) (downCost.drop 11) 2 41590178 8274644 = false := by
  change scan (hit5) (10815026 :: downCost.drop 12) 2 41590178 8274644 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 12) 2 41590178 8274644
    (by decide) (by decide) down5Chunk83 down5Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk86 : scan (hit5) (downCost.drop 11) 1 31266605 18598217 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk87 : scan (hit5) (downCost.drop 10) 2 41590178 8274644 = false := by
  change scan (hit5) (10323573 :: downCost.drop 11) 2 41590178 8274644 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 11) 2 41590178 8274644
    (by decide) (by decide) down5Chunk85 down5Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk88 : scan (hit5) (downCost.drop 10) 1 31811941 18052881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk89 : scan (hit5) (downCost.drop 9) 2 41590178 8274644 = false := by
  change scan (hit5) (9778237 :: downCost.drop 10) 2 41590178 8274644 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 10) 2 41590178 8274644
    (by decide) (by decide) down5Chunk87 down5Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk90 : scan (hit5) (downCost.drop 9) 1 32006347 17858475 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk91 : scan (hit5) (downCost.drop 8) 2 41590178 8274644 = false := by
  change scan (hit5) (9583831 :: downCost.drop 9) 2 41590178 8274644 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 9) 2 41590178 8274644
    (by decide) (by decide) down5Chunk89 down5Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk92 : scan (hit5) (downCost.drop 8) 1 33079598 16785224 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk93 : scan (hit5) (downCost.drop 7) 2 41590178 8274644 = false := by
  change scan (hit5) (8510580 :: downCost.drop 8) 2 41590178 8274644 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 8) 2 41590178 8274644
    (by decide) (by decide) down5Chunk91 down5Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk94 : scan (hit5) (downCost.drop 6) 3 49864822 0 = false := by
  change scan (hit5) (8274644 :: downCost.drop 7) 3 49864822 0 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 7) 3 49864822 0
    (by decide) (by decide) down5Chunk80 down5Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk95 : scan (hit5) (downCost.drop 13) 2 42084555 7780267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk96 : scan (hit5) (downCost.drop 13) 1 30970010 18894812 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk97 : scan (hit5) (downCost.drop 12) 2 42084555 7780267 = false := by
  change scan (hit5) (11114545 :: downCost.drop 13) 2 42084555 7780267 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 13) 2 42084555 7780267
    (by decide) (by decide) down5Chunk95 down5Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk98 : scan (hit5) (downCost.drop 12) 1 31269529 18595293 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk99 : scan (hit5) (downCost.drop 11) 2 42084555 7780267 = false := by
  change scan (hit5) (10815026 :: downCost.drop 12) 2 42084555 7780267 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 12) 2 42084555 7780267
    (by decide) (by decide) down5Chunk97 down5Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk100 : scan (hit5) (downCost.drop 11) 1 31760982 18103840 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk101 : scan (hit5) (downCost.drop 10) 2 42084555 7780267 = false := by
  change scan (hit5) (10323573 :: downCost.drop 11) 2 42084555 7780267 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 11) 2 42084555 7780267
    (by decide) (by decide) down5Chunk99 down5Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk102 : scan (hit5) (downCost.drop 10) 1 32306318 17558504 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk103 : scan (hit5) (downCost.drop 9) 2 42084555 7780267 = false := by
  change scan (hit5) (9778237 :: downCost.drop 10) 2 42084555 7780267 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 10) 2 42084555 7780267
    (by decide) (by decide) down5Chunk101 down5Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk104 : scan (hit5) (downCost.drop 9) 1 32500724 17364098 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk105 : scan (hit5) (downCost.drop 8) 2 42084555 7780267 = false := by
  change scan (hit5) (9583831 :: downCost.drop 9) 2 42084555 7780267 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 9) 2 42084555 7780267
    (by decide) (by decide) down5Chunk103 down5Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk106 : scan (hit5) (downCost.drop 8) 1 33573975 16290847 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk107 : scan (hit5) (downCost.drop 7) 2 42084555 7780267 = false := by
  change scan (hit5) (8510580 :: downCost.drop 8) 2 42084555 7780267 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 8) 2 42084555 7780267
    (by decide) (by decide) down5Chunk105 down5Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk108 : scan (hit5) (downCost.drop 7) 1 33809911 16054911 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk109 : scan (hit5) (downCost.drop 6) 2 42084555 7780267 = false := by
  change scan (hit5) (8274644 :: downCost.drop 7) 2 42084555 7780267 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 7) 2 42084555 7780267
    (by decide) (by decide) down5Chunk107 down5Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk110 : scan (hit5) (downCost.drop 5) 3 49864822 0 = false := by
  change scan (hit5) (7780267 :: downCost.drop 6) 3 49864822 0 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 6) 3 49864822 0
    (by decide) (by decide) down5Chunk94 down5Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk111 : scan (hit5) (downCost.drop 13) 2 42343308 7521514 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk112 : scan (hit5) (downCost.drop 13) 1 31228763 18636059 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk113 : scan (hit5) (downCost.drop 12) 2 42343308 7521514 = false := by
  change scan (hit5) (11114545 :: downCost.drop 13) 2 42343308 7521514 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 13) 2 42343308 7521514
    (by decide) (by decide) down5Chunk111 down5Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk114 : scan (hit5) (downCost.drop 12) 1 31528282 18336540 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk115 : scan (hit5) (downCost.drop 11) 2 42343308 7521514 = false := by
  change scan (hit5) (10815026 :: downCost.drop 12) 2 42343308 7521514 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 12) 2 42343308 7521514
    (by decide) (by decide) down5Chunk113 down5Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk116 : scan (hit5) (downCost.drop 11) 1 32019735 17845087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk117 : scan (hit5) (downCost.drop 10) 2 42343308 7521514 = false := by
  change scan (hit5) (10323573 :: downCost.drop 11) 2 42343308 7521514 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 11) 2 42343308 7521514
    (by decide) (by decide) down5Chunk115 down5Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk118 : scan (hit5) (downCost.drop 10) 1 32565071 17299751 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk119 : scan (hit5) (downCost.drop 9) 2 42343308 7521514 = false := by
  change scan (hit5) (9778237 :: downCost.drop 10) 2 42343308 7521514 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 10) 2 42343308 7521514
    (by decide) (by decide) down5Chunk117 down5Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk120 : scan (hit5) (downCost.drop 9) 1 32759477 17105345 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk121 : scan (hit5) (downCost.drop 8) 2 42343308 7521514 = false := by
  change scan (hit5) (9583831 :: downCost.drop 9) 2 42343308 7521514 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 9) 2 42343308 7521514
    (by decide) (by decide) down5Chunk119 down5Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk122 : scan (hit5) (downCost.drop 8) 1 33832728 16032094 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk123 : scan (hit5) (downCost.drop 7) 2 42343308 7521514 = false := by
  change scan (hit5) (8510580 :: downCost.drop 8) 2 42343308 7521514 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 8) 2 42343308 7521514
    (by decide) (by decide) down5Chunk121 down5Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk124 : scan (hit5) (downCost.drop 7) 1 34068664 15796158 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk125 : scan (hit5) (downCost.drop 6) 2 42343308 7521514 = false := by
  change scan (hit5) (8274644 :: downCost.drop 7) 2 42343308 7521514 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 7) 2 42343308 7521514
    (by decide) (by decide) down5Chunk123 down5Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk126 : scan (hit5) (downCost.drop 6) 1 34563041 15301781 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk127 : scan (hit5) (downCost.drop 5) 2 42343308 7521514 = false := by
  change scan (hit5) (7780267 :: downCost.drop 6) 2 42343308 7521514 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 6) 2 42343308 7521514
    (by decide) (by decide) down5Chunk125 down5Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk128 : scan (hit5) (downCost.drop 4) 3 49864822 0 = false := by
  change scan (hit5) (7521514 :: downCost.drop 5) 3 49864822 0 = false
  exact scan_reassemble (hit5) 7521514 (downCost.drop 5) 3 49864822 0
    (by decide) (by decide) down5Chunk110 down5Chunk127

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk129 : scan (hit5) (downCost.drop 13) 2 44067809 5797013 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk130 : scan (hit5) (downCost.drop 13) 1 32953264 16911558 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk131 : scan (hit5) (downCost.drop 12) 2 44067809 5797013 = false := by
  change scan (hit5) (11114545 :: downCost.drop 13) 2 44067809 5797013 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 13) 2 44067809 5797013
    (by decide) (by decide) down5Chunk129 down5Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk132 : scan (hit5) (downCost.drop 12) 1 33252783 16612039 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk133 : scan (hit5) (downCost.drop 11) 2 44067809 5797013 = false := by
  change scan (hit5) (10815026 :: downCost.drop 12) 2 44067809 5797013 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 12) 2 44067809 5797013
    (by decide) (by decide) down5Chunk131 down5Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk134 : scan (hit5) (downCost.drop 11) 1 33744236 16120586 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk135 : scan (hit5) (downCost.drop 10) 2 44067809 5797013 = false := by
  change scan (hit5) (10323573 :: downCost.drop 11) 2 44067809 5797013 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 11) 2 44067809 5797013
    (by decide) (by decide) down5Chunk133 down5Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk136 : scan (hit5) (downCost.drop 10) 1 34289572 15575250 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk137 : scan (hit5) (downCost.drop 9) 2 44067809 5797013 = false := by
  change scan (hit5) (9778237 :: downCost.drop 10) 2 44067809 5797013 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 10) 2 44067809 5797013
    (by decide) (by decide) down5Chunk135 down5Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk138 : scan (hit5) (downCost.drop 9) 1 34483978 15380844 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk139 : scan (hit5) (downCost.drop 8) 2 44067809 5797013 = false := by
  change scan (hit5) (9583831 :: downCost.drop 9) 2 44067809 5797013 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 9) 2 44067809 5797013
    (by decide) (by decide) down5Chunk137 down5Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk140 : scan (hit5) (downCost.drop 8) 1 35557229 14307593 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk141 : scan (hit5) (downCost.drop 7) 2 44067809 5797013 = false := by
  change scan (hit5) (8510580 :: downCost.drop 8) 2 44067809 5797013 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 8) 2 44067809 5797013
    (by decide) (by decide) down5Chunk139 down5Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk142 : scan (hit5) (downCost.drop 7) 1 35793165 14071657 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk143 : scan (hit5) (downCost.drop 6) 2 44067809 5797013 = false := by
  change scan (hit5) (8274644 :: downCost.drop 7) 2 44067809 5797013 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 7) 2 44067809 5797013
    (by decide) (by decide) down5Chunk141 down5Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk144 : scan (hit5) (downCost.drop 6) 1 36287542 13577280 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk145 : scan (hit5) (downCost.drop 5) 2 44067809 5797013 = false := by
  change scan (hit5) (7780267 :: downCost.drop 6) 2 44067809 5797013 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 6) 2 44067809 5797013
    (by decide) (by decide) down5Chunk143 down5Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk146 : scan (hit5) (downCost.drop 5) 1 36546295 13318527 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk147 : scan (hit5) (downCost.drop 4) 2 44067809 5797013 = false := by
  change scan (hit5) (7521514 :: downCost.drop 5) 2 44067809 5797013 = false
  exact scan_reassemble (hit5) 7521514 (downCost.drop 5) 2 44067809 5797013
    (by decide) (by decide) down5Chunk145 down5Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk148 : scan (hit5) (downCost.drop 3) 3 49864822 0 = false := by
  change scan (hit5) (5797013 :: downCost.drop 4) 3 49864822 0 = false
  exact scan_reassemble (hit5) 5797013 (downCost.drop 4) 3 49864822 0
    (by decide) (by decide) down5Chunk128 down5Chunk147

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk149 : scan (hit5) (downCost.drop 13) 2 46113034 3751788 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk150 : scan (hit5) (downCost.drop 13) 1 34998489 14866333 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk151 : scan (hit5) (downCost.drop 12) 2 46113034 3751788 = false := by
  change scan (hit5) (11114545 :: downCost.drop 13) 2 46113034 3751788 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 13) 2 46113034 3751788
    (by decide) (by decide) down5Chunk149 down5Chunk150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk152 : scan (hit5) (downCost.drop 12) 1 35298008 14566814 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk153 : scan (hit5) (downCost.drop 11) 2 46113034 3751788 = false := by
  change scan (hit5) (10815026 :: downCost.drop 12) 2 46113034 3751788 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 12) 2 46113034 3751788
    (by decide) (by decide) down5Chunk151 down5Chunk152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk154 : scan (hit5) (downCost.drop 11) 1 35789461 14075361 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk155 : scan (hit5) (downCost.drop 10) 2 46113034 3751788 = false := by
  change scan (hit5) (10323573 :: downCost.drop 11) 2 46113034 3751788 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 11) 2 46113034 3751788
    (by decide) (by decide) down5Chunk153 down5Chunk154

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk156 : scan (hit5) (downCost.drop 10) 1 36334797 13530025 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk157 : scan (hit5) (downCost.drop 9) 2 46113034 3751788 = false := by
  change scan (hit5) (9778237 :: downCost.drop 10) 2 46113034 3751788 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 10) 2 46113034 3751788
    (by decide) (by decide) down5Chunk155 down5Chunk156

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk158 : scan (hit5) (downCost.drop 9) 1 36529203 13335619 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk159 : scan (hit5) (downCost.drop 8) 2 46113034 3751788 = false := by
  change scan (hit5) (9583831 :: downCost.drop 9) 2 46113034 3751788 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 9) 2 46113034 3751788
    (by decide) (by decide) down5Chunk157 down5Chunk158

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk160 : scan (hit5) (downCost.drop 8) 1 37602454 12262368 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk161 : scan (hit5) (downCost.drop 7) 2 46113034 3751788 = false := by
  change scan (hit5) (8510580 :: downCost.drop 8) 2 46113034 3751788 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 8) 2 46113034 3751788
    (by decide) (by decide) down5Chunk159 down5Chunk160

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk162 : scan (hit5) (downCost.drop 7) 1 37838390 12026432 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk163 : scan (hit5) (downCost.drop 6) 2 46113034 3751788 = false := by
  change scan (hit5) (8274644 :: downCost.drop 7) 2 46113034 3751788 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 7) 2 46113034 3751788
    (by decide) (by decide) down5Chunk161 down5Chunk162

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk164 : scan (hit5) (downCost.drop 6) 1 38332767 11532055 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk165 : scan (hit5) (downCost.drop 5) 2 46113034 3751788 = false := by
  change scan (hit5) (7780267 :: downCost.drop 6) 2 46113034 3751788 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 6) 2 46113034 3751788
    (by decide) (by decide) down5Chunk163 down5Chunk164

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk166 : scan (hit5) (downCost.drop 5) 1 38591520 11273302 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk167 : scan (hit5) (downCost.drop 4) 2 46113034 3751788 = false := by
  change scan (hit5) (7521514 :: downCost.drop 5) 2 46113034 3751788 = false
  exact scan_reassemble (hit5) 7521514 (downCost.drop 5) 2 46113034 3751788
    (by decide) (by decide) down5Chunk165 down5Chunk166

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk168 : scan (hit5) (downCost.drop 4) 1 40316021 9548801 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk169 : scan (hit5) (downCost.drop 3) 2 46113034 3751788 = false := by
  change scan (hit5) (5797013 :: downCost.drop 4) 2 46113034 3751788 = false
  exact scan_reassemble (hit5) 5797013 (downCost.drop 4) 2 46113034 3751788
    (by decide) (by decide) down5Chunk167 down5Chunk168

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk170 : scan (hit5) (downCost.drop 2) 3 49864822 0 = false := by
  change scan (hit5) (3751788 :: downCost.drop 3) 3 49864822 0 = false
  exact scan_reassemble (hit5) 3751788 (downCost.drop 3) 3 49864822 0
    (by decide) (by decide) down5Chunk148 down5Chunk169

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk171 : scan (hit5) (downCost.drop 13) 2 46872469 2992353 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk172 : scan (hit5) (downCost.drop 13) 1 35757924 14106898 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk173 : scan (hit5) (downCost.drop 12) 2 46872469 2992353 = false := by
  change scan (hit5) (11114545 :: downCost.drop 13) 2 46872469 2992353 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 13) 2 46872469 2992353
    (by decide) (by decide) down5Chunk171 down5Chunk172

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk174 : scan (hit5) (downCost.drop 12) 1 36057443 13807379 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk175 : scan (hit5) (downCost.drop 11) 2 46872469 2992353 = false := by
  change scan (hit5) (10815026 :: downCost.drop 12) 2 46872469 2992353 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 12) 2 46872469 2992353
    (by decide) (by decide) down5Chunk173 down5Chunk174

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk176 : scan (hit5) (downCost.drop 11) 1 36548896 13315926 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk177 : scan (hit5) (downCost.drop 10) 2 46872469 2992353 = false := by
  change scan (hit5) (10323573 :: downCost.drop 11) 2 46872469 2992353 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 11) 2 46872469 2992353
    (by decide) (by decide) down5Chunk175 down5Chunk176

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk178 : scan (hit5) (downCost.drop 10) 1 37094232 12770590 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk179 : scan (hit5) (downCost.drop 9) 2 46872469 2992353 = false := by
  change scan (hit5) (9778237 :: downCost.drop 10) 2 46872469 2992353 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 10) 2 46872469 2992353
    (by decide) (by decide) down5Chunk177 down5Chunk178

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk180 : scan (hit5) (downCost.drop 9) 1 37288638 12576184 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk181 : scan (hit5) (downCost.drop 8) 2 46872469 2992353 = false := by
  change scan (hit5) (9583831 :: downCost.drop 9) 2 46872469 2992353 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 9) 2 46872469 2992353
    (by decide) (by decide) down5Chunk179 down5Chunk180

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk182 : scan (hit5) (downCost.drop 8) 1 38361889 11502933 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk183 : scan (hit5) (downCost.drop 7) 2 46872469 2992353 = false := by
  change scan (hit5) (8510580 :: downCost.drop 8) 2 46872469 2992353 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 8) 2 46872469 2992353
    (by decide) (by decide) down5Chunk181 down5Chunk182

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk184 : scan (hit5) (downCost.drop 7) 1 38597825 11266997 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk185 : scan (hit5) (downCost.drop 6) 2 46872469 2992353 = false := by
  change scan (hit5) (8274644 :: downCost.drop 7) 2 46872469 2992353 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 7) 2 46872469 2992353
    (by decide) (by decide) down5Chunk183 down5Chunk184

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk186 : scan (hit5) (downCost.drop 6) 1 39092202 10772620 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk187 : scan (hit5) (downCost.drop 5) 2 46872469 2992353 = false := by
  change scan (hit5) (7780267 :: downCost.drop 6) 2 46872469 2992353 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 6) 2 46872469 2992353
    (by decide) (by decide) down5Chunk185 down5Chunk186

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk188 : scan (hit5) (downCost.drop 5) 1 39350955 10513867 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk189 : scan (hit5) (downCost.drop 4) 2 46872469 2992353 = false := by
  change scan (hit5) (7521514 :: downCost.drop 5) 2 46872469 2992353 = false
  exact scan_reassemble (hit5) 7521514 (downCost.drop 5) 2 46872469 2992353
    (by decide) (by decide) down5Chunk187 down5Chunk188

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk190 : scan (hit5) (downCost.drop 4) 1 41075456 8789366 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk191 : scan (hit5) (downCost.drop 3) 2 46872469 2992353 = false := by
  change scan (hit5) (5797013 :: downCost.drop 4) 2 46872469 2992353 = false
  exact scan_reassemble (hit5) 5797013 (downCost.drop 4) 2 46872469 2992353
    (by decide) (by decide) down5Chunk189 down5Chunk190

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk192 : scan (hit5) (downCost.drop 3) 1 43120681 6744141 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk193 : scan (hit5) (downCost.drop 2) 2 46872469 2992353 = false := by
  change scan (hit5) (3751788 :: downCost.drop 3) 2 46872469 2992353 = false
  exact scan_reassemble (hit5) 3751788 (downCost.drop 3) 2 46872469 2992353
    (by decide) (by decide) down5Chunk191 down5Chunk192

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk194 : scan (hit5) (downCost.drop 1) 3 49864822 0 = false := by
  change scan (hit5) (2992353 :: downCost.drop 2) 3 49864822 0 = false
  exact scan_reassemble (hit5) 2992353 (downCost.drop 2) 3 49864822 0
    (by decide) (by decide) down5Chunk170 down5Chunk193

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk195 : scan (hit5) (downCost.drop 13) 2 47267555 2597267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk196 : scan (hit5) (downCost.drop 13) 1 36153010 13711812 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk197 : scan (hit5) (downCost.drop 12) 2 47267555 2597267 = false := by
  change scan (hit5) (11114545 :: downCost.drop 13) 2 47267555 2597267 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 13) 2 47267555 2597267
    (by decide) (by decide) down5Chunk195 down5Chunk196

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk198 : scan (hit5) (downCost.drop 12) 1 36452529 13412293 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk199 : scan (hit5) (downCost.drop 11) 2 47267555 2597267 = false := by
  change scan (hit5) (10815026 :: downCost.drop 12) 2 47267555 2597267 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 12) 2 47267555 2597267
    (by decide) (by decide) down5Chunk197 down5Chunk198

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk200 : scan (hit5) (downCost.drop 11) 1 36943982 12920840 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk201 : scan (hit5) (downCost.drop 10) 2 47267555 2597267 = false := by
  change scan (hit5) (10323573 :: downCost.drop 11) 2 47267555 2597267 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 11) 2 47267555 2597267
    (by decide) (by decide) down5Chunk199 down5Chunk200

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk202 : scan (hit5) (downCost.drop 10) 1 37489318 12375504 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk203 : scan (hit5) (downCost.drop 9) 2 47267555 2597267 = false := by
  change scan (hit5) (9778237 :: downCost.drop 10) 2 47267555 2597267 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 10) 2 47267555 2597267
    (by decide) (by decide) down5Chunk201 down5Chunk202

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk204 : scan (hit5) (downCost.drop 9) 1 37683724 12181098 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk205 : scan (hit5) (downCost.drop 8) 2 47267555 2597267 = false := by
  change scan (hit5) (9583831 :: downCost.drop 9) 2 47267555 2597267 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 9) 2 47267555 2597267
    (by decide) (by decide) down5Chunk203 down5Chunk204

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk206 : scan (hit5) (downCost.drop 8) 1 38756975 11107847 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk207 : scan (hit5) (downCost.drop 7) 2 47267555 2597267 = false := by
  change scan (hit5) (8510580 :: downCost.drop 8) 2 47267555 2597267 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 8) 2 47267555 2597267
    (by decide) (by decide) down5Chunk205 down5Chunk206

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk208 : scan (hit5) (downCost.drop 7) 1 38992911 10871911 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk209 : scan (hit5) (downCost.drop 6) 2 47267555 2597267 = false := by
  change scan (hit5) (8274644 :: downCost.drop 7) 2 47267555 2597267 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 7) 2 47267555 2597267
    (by decide) (by decide) down5Chunk207 down5Chunk208

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk210 : scan (hit5) (downCost.drop 6) 1 39487288 10377534 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk211 : scan (hit5) (downCost.drop 5) 2 47267555 2597267 = false := by
  change scan (hit5) (7780267 :: downCost.drop 6) 2 47267555 2597267 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 6) 2 47267555 2597267
    (by decide) (by decide) down5Chunk209 down5Chunk210

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk212 : scan (hit5) (downCost.drop 5) 1 39746041 10118781 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk213 : scan (hit5) (downCost.drop 4) 2 47267555 2597267 = false := by
  change scan (hit5) (7521514 :: downCost.drop 5) 2 47267555 2597267 = false
  exact scan_reassemble (hit5) 7521514 (downCost.drop 5) 2 47267555 2597267
    (by decide) (by decide) down5Chunk211 down5Chunk212

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk214 : scan (hit5) (downCost.drop 4) 1 41470542 8394280 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk215 : scan (hit5) (downCost.drop 3) 2 47267555 2597267 = false := by
  change scan (hit5) (5797013 :: downCost.drop 4) 2 47267555 2597267 = false
  exact scan_reassemble (hit5) 5797013 (downCost.drop 4) 2 47267555 2597267
    (by decide) (by decide) down5Chunk213 down5Chunk214

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk216 : scan (hit5) (downCost.drop 3) 1 43515767 6349055 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk217 : scan (hit5) (downCost.drop 2) 2 47267555 2597267 = false := by
  change scan (hit5) (3751788 :: downCost.drop 3) 2 47267555 2597267 = false
  exact scan_reassemble (hit5) 3751788 (downCost.drop 3) 2 47267555 2597267
    (by decide) (by decide) down5Chunk215 down5Chunk216

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk218 : scan (hit5) (downCost.drop 2) 1 44275202 5589620 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk219 : scan (hit5) (downCost.drop 1) 2 47267555 2597267 = false := by
  change scan (hit5) (2992353 :: downCost.drop 2) 2 47267555 2597267 = false
  exact scan_reassemble (hit5) 2992353 (downCost.drop 2) 2 47267555 2597267
    (by decide) (by decide) down5Chunk217 down5Chunk218

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 3 49864822 0 = false := by
  change scan (hit5) (2597267 :: downCost.drop 1) 3 49864822 0 = false
  exact scan_reassemble (hit5) 2597267 (downCost.drop 1) 3 49864822 0
    (by decide) (by decide) down5Chunk194 down5Chunk219

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 142357548 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 142357548 78525776 3 5 9341408 28660954 downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([2597267,2992353,3751788] : List ℕ).toFinset downCost.toFinset 3 3751788 9341408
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1.H1 := SparseExchangePoints.answer
