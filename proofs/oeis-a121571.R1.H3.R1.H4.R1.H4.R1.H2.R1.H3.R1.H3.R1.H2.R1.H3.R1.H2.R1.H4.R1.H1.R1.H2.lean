import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1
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



private def downCost : List ℕ := [2538458,4296292,5935227,8417408,8878216,10192854,11014675,11409761,12169196,14214421,15938922,16197675,16692052,16927988,18001239,18195645,18740981,19232434,19531953,19941697,20307062,20419567,20917831,21005438,21246169,21389316,21793888,21885093,21927087,22004290,22039667,22104380,22211826,22275509,22310960,22354926,22367370,22389289,22415561,22422763,22440375,22452920,22459007,22461478,22465443,22469404,22470305,22472086,22472709,22472904,22473133,22473191,22473242]
private def upCost : List ℕ := [2057329,3505246,4252781,8235293,14538723,16505714,17518102,19601911,27541801,31268072,37936445,39341263,42224260,46736382,53114776,58180409,63496485,67183676,72935269,81029235,85264088,94122302,105950351,108419965,121306536,123993936,132282514,138000373,146872428,159268018,165714979,169002032,175705131,196873300,211898142,219693617,235866323,244249890,257205767,284527650,289268889,334452447,350551855,378586923,396149027,414281686,420454805,439367244,472225897,492764328,513935738,521135758,543171188,565869837,581377226,589244881,638077506,680956732,689777063,707666310,735129395,763360027,772943249,832296244,852799549,884243361,927477187,983672343,1030394197,1091062896,1141455514,1180357871,1220227359,1247352158,1302931448,1345798233,1374948134]
private def queries : List ℕ := [322421973,323544330,326724050,326833484,326864294,327126751,329594216,329747681]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem downOrder : downCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem upOrder : upCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem qBound : ∀ q ∈ queries, q ≤ 239717577+90030104 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 29088524 then (if q < 24859013 then (if q < 22887783 then (if q < 22026638 then (if q < 21636612 then (if q < 21408151 then (if q < 21295373 then (if q < 21251410 then (if q < 21237981 then (q == 21207171) else (if q < 21242711 then (q == 21237981) else (q == 21242711))) else (if q < 21254020 then (q == 21251410) else (if q < 21271574 then (q == 21254020) else (q == 21271574)))) else (if q < 21344140 then (if q < 21320642 then (q == 21295373) else (if q < 21331309 then (q == 21320642) else (q == 21331309))) else (if q < 21404875 then (q == 21344140) else (if q < 21407485 then (q == 21404875) else (q == 21407485))))) else (if q < 21500438 then (if q < 21453574 then (if q < 21439866 then (q == 21408151) else (if q < 21451250 then (q == 21439866) else (q == 21451250))) else (if q < 21484384 then (q == 21453574) else (if q < 21484774 then (q == 21484384) else (q == 21484774)))) else (if q < 21561616 then (if q < 21507564 then (q == 21500438) else (if q < 21536229 then (q == 21507564) else (q == 21536229))) else (if q < 21591087 then (q == 21561616) else (if q < 21604715 then (q == 21591087) else (q == 21604715)))))) else (if q < 21790077 then (if q < 21736570 then (if q < 21653783 then (if q < 21640207 then (q == 21636612) else (if q < 21651173 then (q == 21640207) else (q == 21651173))) else (if q < 21700521 then (q == 21653783) else (if q < 21731331 then (q == 21700521) else (q == 21731331)))) else (if q < 21762816 then (if q < 21746841 then (q == 21736570) else (if q < 21749641 then (q == 21746841) else (q == 21749641))) else (if q < 21765426 then (q == 21762816) else (if q < 21780451 then (q == 21765426) else (q == 21780451))))) else (if q < 21954706 then (if q < 21875395 then (if q < 21845272 then (q == 21790077) else (if q < 21846004 then (q == 21845272) else (q == 21846004))) else (if q < 21876814 then (q == 21875395) else (if q < 21884094 then (q == 21876814) else (q == 21884094)))) else (if q < 22000912 then (if q < 21985516 then (q == 21954706) else (if q < 21993788 then (q == 21985516) else (q == 21993788))) else (if q < 22001555 then (q == 22000912) else (if q < 22019057 then (q == 22001555) else (q == 22019057))))))) else (if q < 22442999 then (if q < 22247973 then (if q < 22154377 then (if q < 22110125 then (if q < 22037559 then (q == 22026638) else (if q < 22042908 then (q == 22037559) else (q == 22042908))) else (if q < 22137638 then (q == 22110125) else (if q < 22139271 then (q == 22137638) else (q == 22139271)))) else (if q < 22219442 then (if q < 22155020 then (q == 22154377) else (if q < 22198785 then (q == 22155020) else (q == 22198785))) else (if q < 22219559 then (q == 22219442) else (if q < 22226979 then (q == 22219559) else (q == 22226979))))) else (if q < 22352198 then (if q < 22328876 then (if q < 22250369 then (q == 22247973) else (if q < 22255099 then (q == 22250369) else (q == 22255099))) else (if q < 22336413 then (q == 22328876) else (if q < 22338622 then (q == 22336413) else (q == 22338622)))) else (if q < 22367223 then (if q < 22352250 then (q == 22352198) else (if q < 22359686 then (q == 22352250) else (q == 22359686))) else (if q < 22401318 then (q == 22367223) else (if q < 22429487 then (q == 22401318) else (q == 22429487)))))) else (if q < 22741323 then (if q < 22622143 then (if q < 22512826 then (if q < 22448056 then (q == 22442999) else (if q < 22478866 then (q == 22448056) else (q == 22478866))) else (if q < 22519986 then (q == 22512826) else (if q < 22522927 then (q == 22519986) else (q == 22522927)))) else (if q < 22663561 then (if q < 22629680 then (q == 22622143) else (if q < 22631629 then (q == 22629680) else (q == 22631629))) else (if q < 22673451 then (q == 22663561) else (if q < 22676392 then (q == 22673451) else (q == 22676392))))) else (if q < 22785094 then (if q < 22768559 then (if q < 22748447 then (q == 22741323) else (if q < 22748958 then (q == 22748447) else (q == 22748958))) else (if q < 22773530 then (q == 22768559) else (if q < 22776140 then (q == 22773530) else (q == 22776140)))) else (if q < 22858392 then (if q < 22856068 then (q == 22785094) else (if q < 22857660 then (q == 22856068) else (q == 22857660))) else (if q < 22859663 then (q == 22858392) else (if q < 22885173 then (q == 22859663) else (q == 22885173)))))))) else (if q < 23815140 then (if q < 23348801 then (if q < 23141414 then (if q < 22999907 then (if q < 22967094 then (if q < 22889202 then (q == 22887783) else (if q < 22901912 then (q == 22889202) else (q == 22901912))) else (if q < 22969097 then (q == 22967094) else (if q < 22997904 then (q == 22969097) else (q == 22997904)))) else (if q < 23088124 then (if q < 23009533 then (q == 22999907) else (if q < 23013336 then (q == 23009533) else (q == 23013336))) else (if q < 23099090 then (q == 23088124) else (if q < 23099733 then (q == 23099090) else (q == 23099733))))) else (if q < 23239367 then (if q < 23197558 then (if q < 23151659 then (q == 23141414) else (if q < 23166801 then (q == 23151659) else (q == 23166801))) else (if q < 23201918 then (q == 23197558) else (if q < 23228368 then (q == 23201918) else (q == 23228368)))) else (if q < 23287633 then (if q < 23260361 then (q == 23239367) else (if q < 23262364 then (q == 23260361) else (q == 23262364))) else (if q < 23298300 then (q == 23287633) else (if q < 23311131 then (q == 23298300) else (q == 23311131)))))) else (if q < 23603603 then (if q < 23474555 then (if q < 23420565 then (if q < 23355383 then (q == 23348801) else (if q < 23379611 then (q == 23355383) else (q == 23379611))) else (if q < 23451375 then (q == 23420565) else (if q < 23451765 then (q == 23451375) else (q == 23451765)))) else (if q < 23523675 then (if q < 23490825 then (q == 23474555) else (if q < 23516094 then (q == 23490825) else (q == 23516094))) else (if q < 23532374 then (q == 23523675) else (if q < 23551844 then (q == 23532374) else (q == 23551844))))) else (if q < 23716632 then (if q < 23674896 then (if q < 23607198 then (q == 23603603) else (if q < 23642068 then (q == 23607198) else (q == 23642068))) else (if q < 23685839 then (q == 23674896) else (if q < 23713832 then (q == 23685839) else (q == 23713832)))) else (if q < 23762838 then (if q < 23747442 then (q == 23716632) else (if q < 23757068 then (q == 23747442) else (q == 23757068))) else (if q < 23784330 then (q == 23762838) else (if q < 23785918 then (q == 23784330) else (q == 23785918))))))) else (if q < 24409990 then (if q < 24012295 then (if q < 23916303 then (if q < 23869441 then (if q < 23846625 then (q == 23815140) else (if q < 23849235 then (q == 23846625) else (q == 23849235))) else (if q < 23872051 then (q == 23869441) else (if q < 23890916 then (q == 23872051) else (q == 23890916)))) else (if q < 23981485 then (if q < 23967903 then (q == 23916303) else (if q < 23978875 then (q == 23967903) else (q == 23978875))) else (if q < 24009685 then (q == 23981485) else (if q < 24009899 then (q == 24009685) else (q == 24009899))))) else (if q < 24221447 then (if q < 24111478 then (if q < 24077597 then (q == 24012295) else (if q < 24102866 then (q == 24077597) else (q == 24102866))) else (if q < 24121368 then (q == 24111478) else (if q < 24214306 then (q == 24121368) else (q == 24214306)))) else (if q < 24274752 then (if q < 24222090 then (q == 24221447) else (if q < 24272142 then (q == 24222090) else (q == 24272142))) else (if q < 24300021 then (q == 24274752) else (if q < 24367771 then (q == 24300021) else (q == 24367771)))))) else (if q < 24687284 then (if q < 24606736 then (if q < 24510373 then (if q < 24422431 then (q == 24409990) else (if q < 24461253 then (q == 24422431) else (q == 24461253))) else (if q < 24531865 then (q == 24510373) else (if q < 24562675 then (q == 24531865) else (q == 24562675)))) else (if q < 24630552 then (if q < 24614718 then (q == 24606736) else (if q < 24619586 then (q == 24614718) else (q == 24619586))) else (if q < 24638451 then (q == 24630552) else (if q < 24663838 then (q == 24638451) else (q == 24663838))))) else (if q < 24760201 then (if q < 24729020 then (if q < 24715438 then (q == 24687284) else (if q < 24715949 then (q == 24715438) else (q == 24715949))) else (if q < 24735550 then (q == 24729020) else (if q < 24759830 then (q == 24735550) else (q == 24759830)))) else (if q < 24825383 then (if q < 24796718 then (q == 24760201) else (if q < 24825132 then (q == 24796718) else (q == 24825132))) else (if q < 24827528 then (q == 24825383) else (if q < 24856193 then (q == 24827528) else (q == 24856193))))))))) else (if q < 26812829 then (if q < 25881291 then (if q < 25346602 then (if q < 25133756 then (if q < 25055115 then (if q < 24971592 then (if q < 24868903 then (q == 24859013) else (if q < 24968982 then (q == 24868903) else (q == 24968982))) else (if q < 24980291 then (q == 24971592) else (if q < 25022287 then (q == 24980291) else (q == 25022287)))) else (if q < 25097145 then (if q < 25089608 then (q == 25055115) else (if q < 25089985 then (q == 25089608) else (q == 25089985))) else (if q < 25115254 then (q == 25097145) else (if q < 25118650 then (q == 25115254) else (q == 25118650))))) else (if q < 25233835 then (if q < 25206358 then (if q < 25164549 then (q == 25133756) else (if q < 25195359 then (q == 25164549) else (q == 25195359))) else (if q < 25208788 then (q == 25206358) else (if q < 25225223 then (q == 25208788) else (q == 25225223)))) else (if q < 25312484 then (if q < 25243073 then (q == 25233835) else (if q < 25250610 then (q == 25243073) else (q == 25250610))) else (if q < 25315792 then (q == 25312484) else (if q < 25317358 then (q == 25315792) else (q == 25317358)))))) else (if q < 25622719 then (if q < 25457816 then (if q < 25426792 then (if q < 25362253 then (q == 25346602) else (if q < 25422378 then (q == 25362253) else (q == 25422378))) else (if q < 25434819 then (q == 25426792) else (if q < 25457602 then (q == 25434819) else (q == 25457602)))) else (if q < 25575063 then (if q < 25483085 then (q == 25457816) else (if q < 25544253 then (q == 25483085) else (q == 25544253))) else (if q < 25609059 then (q == 25575063) else (if q < 25619124 then (q == 25609059) else (q == 25619124))))) else (if q < 25747938 then (if q < 25729829 then (if q < 25720059 then (q == 25622719) else (if q < 25727826 then (q == 25720059) else (q == 25727826))) else (if q < 25732153 then (q == 25729829) else (if q < 25745328 then (q == 25732153) else (q == 25745328)))) else (if q < 25772589 then (if q < 25752909 then (q == 25747938) else (if q < 25762963 then (q == 25752909) else (q == 25762963))) else (if q < 25837520 then (q == 25772589) else (if q < 25857907 then (q == 25837520) else (q == 25857907))))))) else (if q < 26334762 then (if q < 26093494 then (if q < 26025420 then (if q < 25955860 then (if q < 25883294 then (q == 25881291) else (if q < 25953250 then (q == 25883294) else (q == 25953250))) else (if q < 25958290 then (q == 25955860) else (if q < 25981370 then (q == 25958290) else (q == 25981370)))) else (if q < 26065294 then (if q < 26062684 then (q == 26025420) else (if q < 26064893 then (q == 26062684) else (q == 26064893))) else (if q < 26067503 then (q == 26065294) else (if q < 26078469 then (q == 26067503) else (q == 26078469))))) else (if q < 26181297 then (if q < 26111755 then (if q < 26096104 then (q == 26093494) else (if q < 26109533 then (q == 26096104) else (q == 26109533))) else (if q < 26174327 then (q == 26111755) else (if q < 26176937 then (q == 26174327) else (q == 26176937)))) else (if q < 26237611 then (if q < 26205137 then (q == 26181297) else (if q < 26207747 then (q == 26205137) else (q == 26207747))) else (if q < 26262998 then (q == 26237611) else (if q < 26321134 then (q == 26262998) else (q == 26321134)))))) else (if q < 26605442 then (if q < 26461378 then (if q < 26383830 then (if q < 26355951 then (q == 26334762) else (if q < 26358561 then (q == 26355951) else (q == 26358561))) else (if q < 26430568 then (q == 26383830) else (if q < 26434841 then (q == 26430568) else (q == 26434841)))) else (if q < 26477364 then (if q < 26467594 then (q == 26461378) else (if q < 26470204 then (q == 26467594) else (q == 26470204))) else (if q < 26495473 then (q == 26477364) else (if q < 26545062 then (q == 26495473) else (q == 26545062))))) else (if q < 26723835 then (if q < 26698527 then (if q < 26630829 then (q == 26605442) else (if q < 26654275 then (q == 26630829) else (q == 26654275))) else (if q < 26703395 then (q == 26698527) else (if q < 26717302 then (q == 26703395) else (q == 26717302)))) else (if q < 26742217 then (if q < 26731564 then (q == 26723835) else (if q < 26739607 then (q == 26731564) else (q == 26739607))) else (if q < 26763709 then (q == 26742217) else (if q < 26794519 then (q == 26763709) else (q == 26794519)))))))) else (if q < 27927605 then (if q < 27446062 then (if q < 27075072 then (if q < 26871808 then (if q < 26843639 then (if q < 26826004 then (q == 26812829) else (if q < 26840998 then (q == 26826004) else (q == 26840998))) else (if q < 26867685 then (q == 26843639) else (if q < 26870295 then (q == 26867685) else (q == 26870295)))) else (if q < 26965638 then (if q < 26893072 then (q == 26871808) else (if q < 26895682 then (q == 26893072) else (q == 26895682))) else (if q < 27056976 then (q == 26965638) else (if q < 27070636 then (q == 27056976) else (q == 27070636))))) else (if q < 27200826 then (if q < 27106096 then (if q < 27082245 then (q == 27075072) else (if q < 27105882 then (q == 27082245) else (q == 27105882))) else (if q < 27134265 then (q == 27106096) else (if q < 27180070 then (q == 27134265) else (q == 27180070)))) else (if q < 27368339 then (if q < 27210880 then (q == 27200826) else (if q < 27292597 then (q == 27210880) else (q == 27292597))) else (if q < 27401167 then (q == 27368339) else (if q < 27401810 then (q == 27401167) else (q == 27401810)))))) else (if q < 27643217 then (if q < 27541411 then (if q < 27506187 then (if q < 27473337 then (q == 27446062) else (if q < 27489752 then (q == 27473337) else (q == 27489752))) else (if q < 27510601 then (q == 27506187) else (if q < 27511244 then (q == 27510601) else (q == 27511244)))) else (if q < 27586115 then (if q < 27542054 then (q == 27541411) else (if q < 27557450 then (q == 27542054) else (q == 27557450))) else (if q < 27589710 then (q == 27586115) else (if q < 27617830 then (q == 27589710) else (q == 27617830))))) else (if q < 27804511 then (if q < 27729954 then (if q < 27699144 then (q == 27643217) else (if q < 27710915 then (q == 27699144) else (q == 27710915))) else (if q < 27739580 then (q == 27729954) else (if q < 27803868 then (q == 27739580) else (q == 27803868)))) else (if q < 27831747 then (if q < 27818171 then (q == 27804511) else (if q < 27829137 then (q == 27818171) else (q == 27829137))) else (if q < 27839659 then (q == 27831747) else (if q < 27925281 then (q == 27839659) else (q == 27925281))))))) else (if q < 28545187 then (if q < 28258136 then (if q < 28148702 then (if q < 27992411 then (if q < 27948361 then (q == 27927605) else (if q < 27958415 then (q == 27948361) else (q == 27958415))) else (if q < 28076524 then (q == 27992411) else (if q < 28078746 then (q == 28076524) else (q == 28078746)))) else (if q < 28204602 then (if q < 28151312 then (q == 28148702) else (if q < 28187524 then (q == 28151312) else (q == 28187524))) else (if q < 28220872 then (q == 28204602) else (if q < 28229989 then (q == 28220872) else (q == 28229989))))) else (if q < 28404943 then (if q < 28291556 then (if q < 28260746 then (q == 28258136) else (if q < 28288946 then (q == 28260746) else (q == 28288946))) else (if q < 28304985 then (q == 28291556) else (if q < 28340989 then (q == 28304985) else (q == 28340989)))) else (if q < 28492885 then (if q < 28413555 then (q == 28404943) else (if q < 28458450 then (q == 28413555) else (q == 28458450))) else (if q < 28514377 then (q == 28492885) else (if q < 28522989 then (q == 28514377) else (q == 28522989)))))) else (if q < 28826026 then (if q < 28646350 then (if q < 28554013 then (if q < 28551403 then (q == 28545187) else (if q < 28553799 then (q == 28551403) else (q == 28553799))) else (if q < 28579282 then (q == 28554013) else (if q < 28602098 then (q == 28579282) else (q == 28602098)))) else (if q < 28807644 then (if q < 28711532 then (q == 28646350) else (if q < 28742342 then (q == 28711532) else (q == 28742342))) else (if q < 28816256 then (q == 28807644) else (if q < 28823416 then (q == 28816256) else (q == 28823416))))) else (if q < 28954104 then (if q < 28935059 then (if q < 28841525 then (q == 28826026) else (if q < 28932629 then (q == 28841525) else (q == 28932629))) else (if q < 28937669 then (q == 28935059) else (if q < 28951494 then (q == 28937669) else (q == 28951494)))) else (if q < 29004799 then (if q < 28976881 then (q == 28954104) else (if q < 28979491 then (q == 28976881) else (q == 28979491))) else (if q < 29042063 then (if q < 29037627 then (q == 29004799) else (q == 29037627)) else (if q < 29072873 then (q == 29042063) else (q == 29072873)))))))))) else (if q < 36493689 then (if q < 31956260 then (if q < 30450106 then (if q < 29754805 then (if q < 29524441 then (if q < 29270524 then (if q < 29161090 then (if q < 29091134 then (q == 29088524) else (if q < 29147061 then (q == 29091134) else (q == 29147061))) else (if q < 29177871 then (q == 29161090) else (if q < 29191300 then (q == 29177871) else (q == 29191300)))) else (if q < 29344765 then (if q < 29301334 then (q == 29270524) else (if q < 29335330 then (q == 29301334) else (q == 29335330))) else (if q < 29417331 then (q == 29344765) else (if q < 29440328 then (q == 29417331) else (q == 29440328))))) else (if q < 29601730 then (if q < 29563791 then (if q < 29526765 then (q == 29524441) else (if q < 29557575 then (q == 29526765) else (q == 29557575))) else (if q < 29573561 then (q == 29563791) else (if q < 29591063 then (q == 29573561) else (q == 29591063)))) else (if q < 29701639 then (if q < 29614561 then (q == 29601730) else (if q < 29677906 then (q == 29614561) else (q == 29677906))) else (if q < 29723995 then (q == 29701639) else (if q < 29727026 then (q == 29723995) else (q == 29727026)))))) else (if q < 30050015 then (if q < 29925406 then (if q < 29820032 then (if q < 29755195 then (q == 29754805) else (if q < 29785162 then (q == 29755195) else (q == 29785162))) else (if q < 29835804 then (q == 29820032) else (if q < 29894596 then (q == 29835804) else (q == 29894596)))) else (if q < 29989269 then (if q < 29940802 then (q == 29925406) else (if q < 29963882 then (q == 29940802) else (q == 29963882))) else (if q < 30017262 then (q == 29989269) else (if q < 30047405 then (q == 30017262) else (q == 30047405))))) else (if q < 30190259 then (if q < 30159449 then (if q < 30094267 then (q == 30050015) else (if q < 30156839 then (q == 30094267) else (q == 30156839))) else (if q < 30187649 then (q == 30159449) else (if q < 30187863 then (q == 30187649) else (q == 30187863)))) else (if q < 30380546 then (if q < 30271333 then (q == 30190259) else (if q < 30271976 then (q == 30271333) else (q == 30271976))) else (if q < 30424798 then (q == 30380546) else (if q < 30425441 then (q == 30424798) else (q == 30425441))))))) else (if q < 31128813 then (if q < 30797550 then (if q < 30613341 then (if q < 30489980 then (if q < 30452716 then (q == 30450106) else (if q < 30459876 then (q == 30452716) else (q == 30459876))) else (if q < 30520790 then (q == 30489980) else (if q < 30603451 then (q == 30520790) else (q == 30603451)))) else (if q < 30713420 then (if q < 30685907 then (q == 30613341) else (if q < 30688337 then (q == 30685907) else (q == 30688337))) else (if q < 30783247 then (q == 30713420) else (if q < 30795341 then (q == 30783247) else (q == 30795341))))) else (if q < 31018868 then (if q < 30841802 then (if q < 30808516 then (q == 30797550) else (if q < 30826151 then (q == 30808516) else (q == 30826151))) else (if q < 30906984 then (q == 30841802) else (if q < 30937794 then (q == 30906984) else (q == 30937794)))) else (if q < 31038980 then (if q < 31019379 then (q == 31018868) else (if q < 31021478 then (q == 31019379) else (q == 31021478))) else (if q < 31088608 then (q == 31038980) else (if q < 31128081 then (q == 31088608) else (q == 31128081)))))) else (if q < 31437186 then (if q < 31268325 then (if q < 31174943 then (if q < 31159623 then (q == 31128813) else (if q < 31172333 then (q == 31159623) else (q == 31172333))) else (if q < 31200251 then (q == 31174943) else (if q < 31237515 then (q == 31200251) else (q == 31237515)))) else (if q < 31384322 then (if q < 31275109 then (q == 31268325) else (if q < 31283721 then (q == 31275109) else (q == 31283721))) else (if q < 31422080 then (q == 31384322) else (if q < 31428574 then (q == 31422080) else (q == 31428574))))) else (if q < 31725808 then (if q < 31524566 then (if q < 31472264 then (q == 31437186) else (if q < 31493756 then (q == 31472264) else (q == 31493756))) else (if q < 31530782 then (q == 31524566) else (if q < 31625729 then (q == 31530782) else (q == 31625729)))) else (if q < 31802795 then (if q < 31786515 then (q == 31725808) else (if q < 31787023 then (q == 31786515) else (q == 31787023))) else (if q < 31907793 then (q == 31802795) else (if q < 31930873 then (q == 31907793) else (q == 31930873)))))))) else (if q < 33921260 then (if q < 32908872 then (if q < 32287497 then (if q < 32161337 then (if q < 32061258 then (if q < 32031256 then (q == 31956260) else (if q < 32051368 then (q == 32031256) else (q == 32051368))) else (if q < 32131214 then (q == 32061258) else (if q < 32133824 then (q == 32131214) else (q == 32133824)))) else (if q < 32243258 then (if q < 32184721 then (q == 32161337) else (if q < 32240648 then (q == 32184721) else (q == 32240648))) else (if q < 32271458 then (q == 32243258) else (if q < 32274068 then (q == 32271458) else (q == 32274068))))) else (if q < 32638192 then (if q < 32533915 then (if q < 32440962 then (q == 32287497) else (if q < 32484727 then (q == 32440962) else (q == 32484727))) else (if q < 32536525 then (q == 32533915) else (if q < 32570442 then (q == 32536525) else (q == 32570442)))) else (if q < 32798903 then (if q < 32655328 then (q == 32638192) else (if q < 32687260 then (q == 32655328) else (q == 32687260))) else (if q < 32808793 then (q == 32798903) else (if q < 32881359 then (q == 32808793) else (q == 32881359)))))) else (if q < 33284060 then (if q < 33073646 then (if q < 32990793 then (if q < 32917571 then (q == 32908872) else (if q < 32920181 then (q == 32917571) else (q == 32920181))) else (if q < 33021603 then (q == 32990793) else (if q < 33071036 then (q == 33021603) else (q == 33071036)))) else (if q < 33250712 then (if q < 33143602 then (q == 33073646) else (if q < 33173725 then (q == 33143602) else (q == 33173725))) else (if q < 33253036 then (q == 33250712) else (if q < 33283846 then (q == 33253036) else (q == 33283846))))) else (if q < 33692799 then (if q < 33546303 then (if q < 33385675 then (q == 33284060) else (if q < 33404177 then (q == 33385675) else (q == 33404177))) else (if q < 33556073 then (q == 33546303) else (if q < 33667716 then (q == 33556073) else (q == 33667716)))) else (if q < 33821181 then (if q < 33709538 then (q == 33692799) else (if q < 33809617 then (q == 33709538) else (q == 33809617))) else (if q < 33889545 then (q == 33821181) else (if q < 33893140 then (q == 33889545) else (q == 33893140))))))) else (if q < 35220027 then (if q < 34654251 then (if q < 34135177 then (if q < 34018359 then (if q < 33998247 then (q == 33921260) else (if q < 34002574 then (q == 33998247) else (q == 34002574))) else (if q < 34033384 then (q == 34018359) else (if q < 34043010 then (q == 34033384) else (q == 34043010)))) else (if q < 34295841 then (if q < 34151712 then (q == 34135177) else (if q < 34254488 then (q == 34151712) else (q == 34254488))) else (if q < 34407953 then (q == 34295841) else (if q < 34508032 then (q == 34407953) else (q == 34508032))))) else (if q < 35014962 then (if q < 34905528 then (if q < 34765894 then (q == 34654251) else (if q < 34882712 then (q == 34765894) else (q == 34882712))) else (if q < 35001380 then (q == 34905528) else (if q < 35003990 then (q == 35001380) else (q == 35003990)))) else (if q < 35140716 then (if q < 35045772 then (q == 35014962) else (if q < 35110593 then (q == 35045772) else (q == 35110593))) else (if q < 35154845 then (q == 35140716) else (if q < 35157455 then (q == 35154845) else (q == 35157455)))))) else (if q < 35776608 then (if q < 35481301 then (if q < 35308229 then (if q < 35250837 then (q == 35220027) else (if q < 35257534 then (q == 35250837) else (q == 35257534))) else (if q < 35341057 then (q == 35308229) else (if q < 35450491 then (q == 35341057) else (q == 35450491)))) else (if q < 35743758 then (if q < 35513294 then (q == 35481301) else (if q < 35666639 then (q == 35513294) else (q == 35666639))) else (if q < 35751525 then (q == 35743758) else (if q < 35769027 then (q == 35751525) else (q == 35769027))))) else (if q < 36102168 then (if q < 36005069 then (if q < 35888251 then (q == 35776608) else (if q < 35904990 then (q == 35888251) else (q == 35904990))) else (if q < 36013768 then (q == 36005069) else (if q < 36088592 then (q == 36013768) else (q == 36088592)))) else (if q < 36228836 then (if q < 36167233 then (q == 36102168) else (if q < 36198026 then (q == 36167233) else (q == 36198026))) else (if q < 36462879 then (if q < 36353445 then (q == 36228836) else (q == 36353445)) else (if q < 36491293 then (q == 36462879) else (q == 36491293))))))))) else (if q < 41344067 then (if q < 38956328 then (if q < 37775694 then (if q < 37098771 then (if q < 36872519 then (if q < 36781415 then (if q < 36756146 then (q == 36493689) else (if q < 36763306 then (q == 36756146) else (q == 36763306))) else (if q < 36788996 then (q == 36781415) else (if q < 36849703 then (q == 36788996) else (q == 36849703)))) else (if q < 36981953 then (if q < 36891384 then (q == 36872519) else (if q < 36916771 then (q == 36891384) else (q == 36916771))) else (if q < 36989337 then (q == 36981953) else (if q < 37012763 then (q == 36989337) else (q == 37012763))))) else (if q < 37224525 then (if q < 37114556 then (if q < 37100980 then (q == 37098771) else (if q < 37111946 then (q == 37100980) else (q == 37111946))) else (if q < 37129581 then (q == 37114556) else (if q < 37210414 then (q == 37129581) else (q == 37210414)))) else (if q < 37392038 then (if q < 37241224 then (q == 37224525) else (if q < 37275220 then (q == 37241224) else (q == 37275220))) else (if q < 37503681 then (q == 37392038) else (if q < 37687752 then (q == 37503681) else (q == 37687752)))))) else (if q < 38236913 then (if q < 37972060 then (if q < 37862091 then (if q < 37797186 then (q == 37775694) else (if q < 37827996 then (q == 37797186) else (q == 37827996))) else (if q < 37903772 then (q == 37862091) else (if q < 37929159 then (q == 37903772) else (q == 37929159)))) else (if q < 38134224 then (if q < 37980759 then (q == 37972060) else (if q < 38090453 then (q == 37980759) else (q == 38090453))) else (if q < 38211223 then (q == 38134224) else (if q < 38234303 then (q == 38211223) else (q == 38234303))))) else (if q < 38546688 then (if q < 38429870 then (if q < 38320436 then (q == 38236913) else (if q < 38364688 then (q == 38320436) else (q == 38364688))) else (if q < 38437254 then (q == 38429870) else (if q < 38460680 then (q == 38437254) else (q == 38460680)))) else (if q < 38748406 then (if q < 38577498 then (q == 38546688) else (if q < 38723137 then (q == 38577498) else (q == 38723137))) else (if q < 38839955 then (q == 38748406) else (if q < 38865224 then (q == 38839955) else (q == 38865224))))))) else (if q < 40012968 then (if q < 39325033 then (if q < 39112223 then (if q < 39065762 then (if q < 38958758 then (q == 38956328) else (if q < 38984448 then (q == 38958758) else (q == 38984448))) else (if q < 39067971 then (q == 39065762) else (if q < 39096572 then (q == 39067971) else (q == 39096572)))) else (if q < 39208215 then (if q < 39177405 then (q == 39112223) else (if q < 39184789 then (q == 39177405) else (q == 39184789))) else (if q < 39223611 then (q == 39208215) else (if q < 39294223 then (q == 39223611) else (q == 39294223))))) else (if q < 39859503 then (if q < 39470672 then (if q < 39359029 then (q == 39325033) else (if q < 39377076 then (q == 39359029) else (q == 39377076))) else (if q < 39587490 then (q == 39470672) else (if q < 39742685 then (q == 39587490) else (q == 39742685)))) else (if q < 39968716 then (if q < 39870763 then (q == 39859503) else (if q < 39896150 then (q == 39870763) else (q == 39896150))) else (if q < 39971146 then (q == 39968716) else (if q < 39987581 then (q == 39971146) else (q == 39987581)))))) else (if q < 40557918 then (if q < 40211348 then (if q < 40108960 then (if q < 40071104 then (q == 40012968) else (if q < 40078150 then (q == 40071104) else (q == 40078150))) else (if q < 40124611 then (q == 40108960) else (if q < 40180538 then (q == 40124611) else (q == 40180538)))) else (if q < 40473805 then (if q < 40371417 then (q == 40211348) else (if q < 40404245 then (q == 40371417) else (q == 40404245))) else (if q < 40513679 then (q == 40473805) else (if q < 40544489 then (q == 40513679) else (q == 40544489))))) else (if q < 41190602 then (if q < 40832215 then (if q < 40711383 then (q == 40557918) else (if q < 40806946 then (q == 40711383) else (q == 40806946))) else (if q < 41083492 then (q == 40832215) else (if q < 41151780 then (q == 41083492) else (q == 41151780)))) else (if q < 41261214 then (if q < 41192926 then (q == 41190602) else (if q < 41223736 then (q == 41192926) else (q == 41223736))) else (if q < 41292024 then (q == 41261214) else (if q < 41307420 then (q == 41292024) else (q == 41307420)))))))) else (if q < 45051836 then (if q < 42838882 then (if q < 41826494 then (if q < 41526067 then (if q < 41460885 then (if q < 41414023 then (q == 41344067) else (if q < 41416633 then (q == 41414023) else (q == 41416633))) else (if q < 41486193 then (q == 41460885) else (if q < 41523457 then (q == 41486193) else (q == 41523457)))) else (if q < 41556877 then (if q < 41554267 then (q == 41526067) else (if q < 41554481 then (q == 41554267) else (q == 41554481))) else (if q < 41816724 then (q == 41556877) else (if q < 41819334 then (q == 41816724) else (q == 41819334))))) else (if q < 42091602 then (if q < 41954572 then (if q < 41844603 then (q == 41826494) else (if q < 41938137 then (q == 41844603) else (q == 41938137))) else (if q < 41979959 then (q == 41954572) else (if q < 42054955 then (q == 41979959) else (q == 42054955)))) else (if q < 42273602 then (if q < 42164168 then (q == 42091602) else (if q < 42208420 then (q == 42164168) else (q == 42208420))) else (if q < 42304412 then (q == 42273602) else (if q < 42566869 then (q == 42304412) else (q == 42566869)))))) else (if q < 43427876 then (if q < 43159917 then (if q < 42992347 then (if q < 42941270 then (q == 42838882) else (if q < 42966960 then (q == 42941270) else (q == 42966960))) else (if q < 43050483 then (q == 42992347) else (if q < 43094735 then (q == 43050483) else (q == 43094735)))) else (if q < 43274411 then (if q < 43167301 then (q == 43159917) else (if q < 43190727 then (q == 43167301) else (q == 43190727))) else (if q < 43276735 then (q == 43274411) else (if q < 43307545 then (q == 43276735) else (q == 43307545))))) else (if q < 44175411 then (if q < 43953658 then (if q < 43453184 then (q == 43427876) else (if q < 43570002 then (q == 43453184) else (q == 43570002))) else (if q < 44021946 then (q == 43953658) else (if q < 44107123 then (q == 44021946) else (q == 44107123)))) else (if q < 44437654 then (if q < 44284189 then (q == 44175411) else (if q < 44286799 then (q == 44284189) else (q == 44286799))) else (if q < 44440264 then (q == 44437654) else (if q < 45034334 then (q == 44440264) else (q == 45034334))))))) else (if q < 49463347 then (if q < 46256114 then (if q < 45920649 then (if q < 45243726 then (if q < 45134292 then (q == 45051836) else (if q < 45187799 then (q == 45134292) else (q == 45187799))) else (if q < 45274536 then (q == 45243726) else (if q < 45536993 then (q == 45274536) else (q == 45536993)))) else (if q < 46146680 then (if q < 46037467 then (q == 45920649) else (if q < 46074114 then (q == 46037467) else (q == 46074114))) else (if q < 46174193 then (q == 46146680) else (if q < 46190932 then (q == 46174193) else (q == 46190932))))) else (if q < 48157923 then (if q < 47135645 then (if q < 46286924 then (q == 46256114) else (if q < 46549381 then (q == 46286924) else (q == 46549381))) else (if q < 48004458 then (q == 47135645) else (if q < 48148033 then (q == 48004458) else (q == 48148033)))) else (if q < 49170311 then (if q < 48258002 then (q == 48157923) else (if q < 49016846 then (q == 48258002) else (q == 49016846))) else (if q < 49270390 then (q == 49170311) else (if q < 49353913 then (q == 49270390) else (q == 49353913)))))) else (if q < 52559544 then (if q < 51547156 then (if q < 50115024 then (if q < 49494157 then (q == 49463347) else (if q < 49756614 then (q == 49494157) else (q == 49756614))) else (if q < 51237381 then (q == 50115024) else (if q < 51437722 then (q == 51237381) else (q == 51437722)))) else (if q < 52224079 then (if q < 51577966 then (q == 51547156) else (if q < 51840423 then (q == 51577966) else (q == 51840423))) else (if q < 52377544 then (q == 52224079) else (if q < 52450110 then (q == 52377544) else (q == 52450110))))) else (if q < 54526535 then (if q < 54307888 then (if q < 52590354 then (q == 52559544) else (if q < 52852811 then (q == 52590354) else (q == 52852811))) else (if q < 54417101 then (q == 54307888) else (if q < 54461353 then (q == 54417101) else (q == 54461353)))) else (if q < 55320276 then (if q < 54557345 then (q == 54526535) else (if q < 54819802 then (q == 54557345) else (q == 54819802))) else (if q < 57287267 then (if q < 55473741 then (q == 55320276) else (q == 55473741)) else (if q < 57440732 then (q == 57287267) else (q == 57440732)))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 239717577 21187385 hit5) (upCost.drop 0) 5 68842719 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 5) 4 57440732 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 6) 3 48562516 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 6) 2 38369662 19071070 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 5) 3 48562516 8878216 = false := by
  change scan (hit5) (10192854 :: downCost.drop 6) 3 48562516 8878216 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 6) 3 48562516 8878216
    (by decide) (by decide) down5Chunk1 down5Chunk2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 4) 4 57440732 0 = false := by
  change scan (hit5) (8878216 :: downCost.drop 5) 4 57440732 0 = false
  exact scan_reassemble (hit5) 8878216 (downCost.drop 5) 4 57440732 0
    (by decide) (by decide) down5Chunk0 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 6) 3 49023324 8417408 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 6) 2 38830470 18610262 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 5) 3 49023324 8417408 = false := by
  change scan (hit5) (10192854 :: downCost.drop 6) 3 49023324 8417408 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 6) 3 49023324 8417408
    (by decide) (by decide) down5Chunk5 down5Chunk6

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 5) 2 40145108 17295624 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 4) 3 49023324 8417408 = false := by
  change scan (hit5) (8878216 :: downCost.drop 5) 3 49023324 8417408 = false
  exact scan_reassemble (hit5) 8878216 (downCost.drop 5) 3 49023324 8417408
    (by decide) (by decide) down5Chunk7 down5Chunk8

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 3) 4 57440732 0 = false := by
  change scan (hit5) (8417408 :: downCost.drop 4) 4 57440732 0 = false
  exact scan_reassemble (hit5) 8417408 (downCost.drop 4) 4 57440732 0
    (by decide) (by decide) down5Chunk4 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 7) 3 51505505 5935227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 7) 2 40490830 16949902 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 6) 3 51505505 5935227 = false := by
  change scan (hit5) (11014675 :: downCost.drop 7) 3 51505505 5935227 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 7) 3 51505505 5935227
    (by decide) (by decide) down5Chunk11 down5Chunk12

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 6) 2 41312651 16128081 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 5) 3 51505505 5935227 = false := by
  change scan (hit5) (10192854 :: downCost.drop 6) 3 51505505 5935227 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 6) 3 51505505 5935227
    (by decide) (by decide) down5Chunk13 down5Chunk14

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 6) 2 42627289 14813443 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 6) 1 32434435 25006297 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 5) 2 42627289 14813443 = false := by
  change scan (hit5) (10192854 :: downCost.drop 6) 2 42627289 14813443 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 6) 2 42627289 14813443
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 4) 3 51505505 5935227 = false := by
  change scan (hit5) (8878216 :: downCost.drop 5) 3 51505505 5935227 = false
  exact scan_reassemble (hit5) 8878216 (downCost.drop 5) 3 51505505 5935227
    (by decide) (by decide) down5Chunk15 down5Chunk18

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 7) 2 43088097 14352635 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 7) 1 32073422 25367310 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 6) 2 43088097 14352635 = false := by
  change scan (hit5) (11014675 :: downCost.drop 7) 2 43088097 14352635 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 7) 2 43088097 14352635
    (by decide) (by decide) down5Chunk20 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 6) 1 32895243 24545489 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 5) 2 43088097 14352635 = false := by
  change scan (hit5) (10192854 :: downCost.drop 6) 2 43088097 14352635 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 6) 2 43088097 14352635
    (by decide) (by decide) down5Chunk22 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 5) 1 34209881 23230851 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 4) 2 43088097 14352635 = false := by
  change scan (hit5) (8878216 :: downCost.drop 5) 2 43088097 14352635 = false
  exact scan_reassemble (hit5) 8878216 (downCost.drop 5) 2 43088097 14352635
    (by decide) (by decide) down5Chunk24 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 3) 3 51505505 5935227 = false := by
  change scan (hit5) (8417408 :: downCost.drop 4) 3 51505505 5935227 = false
  exact scan_reassemble (hit5) 8417408 (downCost.drop 4) 3 51505505 5935227
    (by decide) (by decide) down5Chunk19 down5Chunk26

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 2) 4 57440732 0 = false := by
  change scan (hit5) (5935227 :: downCost.drop 3) 4 57440732 0 = false
  exact scan_reassemble (hit5) 5935227 (downCost.drop 3) 4 57440732 0
    (by decide) (by decide) down5Chunk10 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 8) 3 53144440 4296292 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 8) 2 41734679 15706053 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 7) 3 53144440 4296292 = false := by
  change scan (hit5) (11409761 :: downCost.drop 8) 3 53144440 4296292 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 8) 3 53144440 4296292
    (by decide) (by decide) down5Chunk29 down5Chunk30

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan (hit5) (downCost.drop 7) 2 42129765 15310967 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan (hit5) (downCost.drop 6) 3 53144440 4296292 = false := by
  change scan (hit5) (11014675 :: downCost.drop 7) 3 53144440 4296292 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 7) 3 53144440 4296292
    (by decide) (by decide) down5Chunk31 down5Chunk32

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan (hit5) (downCost.drop 7) 2 42951586 14489146 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan (hit5) (downCost.drop 7) 1 31936911 25503821 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan (hit5) (downCost.drop 6) 2 42951586 14489146 = false := by
  change scan (hit5) (11014675 :: downCost.drop 7) 2 42951586 14489146 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 7) 2 42951586 14489146
    (by decide) (by decide) down5Chunk34 down5Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan (hit5) (downCost.drop 5) 3 53144440 4296292 = false := by
  change scan (hit5) (10192854 :: downCost.drop 6) 3 53144440 4296292 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 6) 3 53144440 4296292
    (by decide) (by decide) down5Chunk33 down5Chunk36

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan (hit5) (downCost.drop 10) 2 44266224 13174508 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan (hit5) (downCost.drop 10) 1 30051803 27388929 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan (hit5) (downCost.drop 9) 2 44266224 13174508 = false := by
  change scan (hit5) (14214421 :: downCost.drop 10) 2 44266224 13174508 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 10) 2 44266224 13174508
    (by decide) (by decide) down5Chunk38 down5Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan (hit5) (downCost.drop 9) 1 32097028 25343704 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan (hit5) (downCost.drop 8) 2 44266224 13174508 = false := by
  change scan (hit5) (12169196 :: downCost.drop 9) 2 44266224 13174508 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 9) 2 44266224 13174508
    (by decide) (by decide) down5Chunk40 down5Chunk41

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan (hit5) (downCost.drop 8) 1 32856463 24584269 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan (hit5) (downCost.drop 7) 2 44266224 13174508 = false := by
  change scan (hit5) (11409761 :: downCost.drop 8) 2 44266224 13174508 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 8) 2 44266224 13174508
    (by decide) (by decide) down5Chunk42 down5Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan (hit5) (downCost.drop 7) 1 33251549 24189183 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan (hit5) (downCost.drop 6) 2 44266224 13174508 = false := by
  change scan (hit5) (11014675 :: downCost.drop 7) 2 44266224 13174508 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 7) 2 44266224 13174508
    (by decide) (by decide) down5Chunk44 down5Chunk45

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan (hit5) (downCost.drop 6) 1 34073370 23367362 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan (hit5) (downCost.drop 5) 2 44266224 13174508 = false := by
  change scan (hit5) (10192854 :: downCost.drop 6) 2 44266224 13174508 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 6) 2 44266224 13174508
    (by decide) (by decide) down5Chunk46 down5Chunk47

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan (hit5) (downCost.drop 4) 3 53144440 4296292 = false := by
  change scan (hit5) (8878216 :: downCost.drop 5) 3 53144440 4296292 = false
  exact scan_reassemble (hit5) 8878216 (downCost.drop 5) 3 53144440 4296292
    (by decide) (by decide) down5Chunk37 down5Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan (hit5) (downCost.drop 14) 2 44727032 12713700 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan (hit5) (downCost.drop 14) 1 27799044 29641688 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan (hit5) (downCost.drop 13) 2 44727032 12713700 = false := by
  change scan (hit5) (16927988 :: downCost.drop 14) 2 44727032 12713700 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 14) 2 44727032 12713700
    (by decide) (by decide) down5Chunk50 down5Chunk51

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan (hit5) (downCost.drop 13) 1 28034980 29405752 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan (hit5) (downCost.drop 12) 2 44727032 12713700 = false := by
  change scan (hit5) (16692052 :: downCost.drop 13) 2 44727032 12713700 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 13) 2 44727032 12713700
    (by decide) (by decide) down5Chunk52 down5Chunk53

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan (hit5) (downCost.drop 12) 1 28529357 28911375 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan (hit5) (downCost.drop 11) 2 44727032 12713700 = false := by
  change scan (hit5) (16197675 :: downCost.drop 12) 2 44727032 12713700 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 12) 2 44727032 12713700
    (by decide) (by decide) down5Chunk54 down5Chunk55

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan (hit5) (downCost.drop 11) 1 28788110 28652622 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan (hit5) (downCost.drop 10) 2 44727032 12713700 = false := by
  change scan (hit5) (15938922 :: downCost.drop 11) 2 44727032 12713700 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 11) 2 44727032 12713700
    (by decide) (by decide) down5Chunk56 down5Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan (hit5) (downCost.drop 10) 1 30512611 26928121 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan (hit5) (downCost.drop 9) 2 44727032 12713700 = false := by
  change scan (hit5) (14214421 :: downCost.drop 10) 2 44727032 12713700 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 10) 2 44727032 12713700
    (by decide) (by decide) down5Chunk58 down5Chunk59

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan (hit5) (downCost.drop 9) 1 32557836 24882896 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan (hit5) (downCost.drop 8) 2 44727032 12713700 = false := by
  change scan (hit5) (12169196 :: downCost.drop 9) 2 44727032 12713700 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 9) 2 44727032 12713700
    (by decide) (by decide) down5Chunk60 down5Chunk61

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan (hit5) (downCost.drop 8) 1 33317271 24123461 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan (hit5) (downCost.drop 7) 2 44727032 12713700 = false := by
  change scan (hit5) (11409761 :: downCost.drop 8) 2 44727032 12713700 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 8) 2 44727032 12713700
    (by decide) (by decide) down5Chunk62 down5Chunk63

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan (hit5) (downCost.drop 7) 1 33712357 23728375 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan (hit5) (downCost.drop 6) 2 44727032 12713700 = false := by
  change scan (hit5) (11014675 :: downCost.drop 7) 2 44727032 12713700 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 7) 2 44727032 12713700
    (by decide) (by decide) down5Chunk64 down5Chunk65

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan (hit5) (downCost.drop 6) 1 34534178 22906554 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan (hit5) (downCost.drop 5) 2 44727032 12713700 = false := by
  change scan (hit5) (10192854 :: downCost.drop 6) 2 44727032 12713700 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 6) 2 44727032 12713700
    (by decide) (by decide) down5Chunk66 down5Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan (hit5) (downCost.drop 5) 1 35848816 21591916 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan (hit5) (downCost.drop 4) 2 44727032 12713700 = false := by
  change scan (hit5) (8878216 :: downCost.drop 5) 2 44727032 12713700 = false
  exact scan_reassemble (hit5) 8878216 (downCost.drop 5) 2 44727032 12713700
    (by decide) (by decide) down5Chunk68 down5Chunk69

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan (hit5) (downCost.drop 3) 3 53144440 4296292 = false := by
  change scan (hit5) (8417408 :: downCost.drop 4) 3 53144440 4296292 = false
  exact scan_reassemble (hit5) 8417408 (downCost.drop 4) 3 53144440 4296292
    (by decide) (by decide) down5Chunk49 down5Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan (hit5) (downCost.drop 19) 2 47209213 10231519 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan (hit5) (downCost.drop 19) 1 27677260 29763472 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan (hit5) (downCost.drop 18) 2 47209213 10231519 = false := by
  change scan (hit5) (19531953 :: downCost.drop 19) 2 47209213 10231519 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 19) 2 47209213 10231519
    (by decide) (by decide) down5Chunk72 down5Chunk73

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan (hit5) (downCost.drop 18) 1 27976779 29463953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan (hit5) (downCost.drop 17) 2 47209213 10231519 = false := by
  change scan (hit5) (19232434 :: downCost.drop 18) 2 47209213 10231519 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 18) 2 47209213 10231519
    (by decide) (by decide) down5Chunk74 down5Chunk75

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan (hit5) (downCost.drop 17) 1 28468232 28972500 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan (hit5) (downCost.drop 16) 2 47209213 10231519 = false := by
  change scan (hit5) (18740981 :: downCost.drop 17) 2 47209213 10231519 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 17) 2 47209213 10231519
    (by decide) (by decide) down5Chunk76 down5Chunk77

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan (hit5) (downCost.drop 16) 1 29013568 28427164 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan (hit5) (downCost.drop 15) 2 47209213 10231519 = false := by
  change scan (hit5) (18195645 :: downCost.drop 16) 2 47209213 10231519 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 16) 2 47209213 10231519
    (by decide) (by decide) down5Chunk78 down5Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan (hit5) (downCost.drop 15) 1 29207974 28232758 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk82 : scan (hit5) (downCost.drop 14) 2 47209213 10231519 = false := by
  change scan (hit5) (18001239 :: downCost.drop 15) 2 47209213 10231519 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 15) 2 47209213 10231519
    (by decide) (by decide) down5Chunk80 down5Chunk81

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk83 : scan (hit5) (downCost.drop 14) 1 30281225 27159507 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk84 : scan (hit5) (downCost.drop 13) 2 47209213 10231519 = false := by
  change scan (hit5) (16927988 :: downCost.drop 14) 2 47209213 10231519 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 14) 2 47209213 10231519
    (by decide) (by decide) down5Chunk82 down5Chunk83

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk85 : scan (hit5) (downCost.drop 13) 1 30517161 26923571 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk86 : scan (hit5) (downCost.drop 12) 2 47209213 10231519 = false := by
  change scan (hit5) (16692052 :: downCost.drop 13) 2 47209213 10231519 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 13) 2 47209213 10231519
    (by decide) (by decide) down5Chunk84 down5Chunk85

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk87 : scan (hit5) (downCost.drop 12) 1 31011538 26429194 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk88 : scan (hit5) (downCost.drop 11) 2 47209213 10231519 = false := by
  change scan (hit5) (16197675 :: downCost.drop 12) 2 47209213 10231519 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 12) 2 47209213 10231519
    (by decide) (by decide) down5Chunk86 down5Chunk87

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk89 : scan (hit5) (downCost.drop 11) 1 31270291 26170441 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk90 : scan (hit5) (downCost.drop 10) 2 47209213 10231519 = false := by
  change scan (hit5) (15938922 :: downCost.drop 11) 2 47209213 10231519 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 11) 2 47209213 10231519
    (by decide) (by decide) down5Chunk88 down5Chunk89

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk91 : scan (hit5) (downCost.drop 10) 1 32994792 24445940 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk92 : scan (hit5) (downCost.drop 9) 2 47209213 10231519 = false := by
  change scan (hit5) (14214421 :: downCost.drop 10) 2 47209213 10231519 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 10) 2 47209213 10231519
    (by decide) (by decide) down5Chunk90 down5Chunk91

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk93 : scan (hit5) (downCost.drop 9) 1 35040017 22400715 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk94 : scan (hit5) (downCost.drop 8) 2 47209213 10231519 = false := by
  change scan (hit5) (12169196 :: downCost.drop 9) 2 47209213 10231519 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 9) 2 47209213 10231519
    (by decide) (by decide) down5Chunk92 down5Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk95 : scan (hit5) (downCost.drop 8) 1 35799452 21641280 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk96 : scan (hit5) (downCost.drop 7) 2 47209213 10231519 = false := by
  change scan (hit5) (11409761 :: downCost.drop 8) 2 47209213 10231519 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 8) 2 47209213 10231519
    (by decide) (by decide) down5Chunk94 down5Chunk95

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk97 : scan (hit5) (downCost.drop 7) 1 36194538 21246194 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk98 : scan (hit5) (downCost.drop 6) 2 47209213 10231519 = false := by
  change scan (hit5) (11014675 :: downCost.drop 7) 2 47209213 10231519 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 7) 2 47209213 10231519
    (by decide) (by decide) down5Chunk96 down5Chunk97

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk99 : scan (hit5) (downCost.drop 6) 1 37016359 20424373 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk100 : scan (hit5) (downCost.drop 5) 2 47209213 10231519 = false := by
  change scan (hit5) (10192854 :: downCost.drop 6) 2 47209213 10231519 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 6) 2 47209213 10231519
    (by decide) (by decide) down5Chunk98 down5Chunk99

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk101 : scan (hit5) (downCost.drop 5) 1 38330997 19109735 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk102 : scan (hit5) (downCost.drop 4) 2 47209213 10231519 = false := by
  change scan (hit5) (8878216 :: downCost.drop 5) 2 47209213 10231519 = false
  exact scan_reassemble (hit5) 8878216 (downCost.drop 5) 2 47209213 10231519
    (by decide) (by decide) down5Chunk100 down5Chunk101

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk103 : scan (hit5) (downCost.drop 4) 1 38791805 18648927 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk104 : scan (hit5) (downCost.drop 3) 2 47209213 10231519 = false := by
  change scan (hit5) (8417408 :: downCost.drop 4) 2 47209213 10231519 = false
  exact scan_reassemble (hit5) 8417408 (downCost.drop 4) 2 47209213 10231519
    (by decide) (by decide) down5Chunk102 down5Chunk103

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk105 : scan (hit5) (downCost.drop 2) 3 53144440 4296292 = false := by
  change scan (hit5) (5935227 :: downCost.drop 3) 3 53144440 4296292 = false
  exact scan_reassemble (hit5) 5935227 (downCost.drop 3) 3 53144440 4296292
    (by decide) (by decide) down5Chunk71 down5Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk106 : scan (hit5) (downCost.drop 1) 4 57440732 0 = false := by
  change scan (hit5) (4296292 :: downCost.drop 2) 4 57440732 0 = false
  exact scan_reassemble (hit5) 4296292 (downCost.drop 2) 4 57440732 0
    (by decide) (by decide) down5Chunk28 down5Chunk105

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk107 : scan (hit5) (downCost.drop 9) 3 54902274 2538458 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk108 : scan (hit5) (downCost.drop 9) 2 42733078 14707654 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk109 : scan (hit5) (downCost.drop 8) 3 54902274 2538458 = false := by
  change scan (hit5) (12169196 :: downCost.drop 9) 3 54902274 2538458 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 9) 3 54902274 2538458
    (by decide) (by decide) down5Chunk107 down5Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk110 : scan (hit5) (downCost.drop 8) 2 43492513 13948219 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk111 : scan (hit5) (downCost.drop 7) 3 54902274 2538458 = false := by
  change scan (hit5) (11409761 :: downCost.drop 8) 3 54902274 2538458 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 8) 3 54902274 2538458
    (by decide) (by decide) down5Chunk109 down5Chunk110

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk112 : scan (hit5) (downCost.drop 9) 2 43887599 13553133 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk113 : scan (hit5) (downCost.drop 9) 1 31718403 25722329 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk114 : scan (hit5) (downCost.drop 8) 2 43887599 13553133 = false := by
  change scan (hit5) (12169196 :: downCost.drop 9) 2 43887599 13553133 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 9) 2 43887599 13553133
    (by decide) (by decide) down5Chunk112 down5Chunk113

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk115 : scan (hit5) (downCost.drop 8) 1 32477838 24962894 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk116 : scan (hit5) (downCost.drop 7) 2 43887599 13553133 = false := by
  change scan (hit5) (11409761 :: downCost.drop 8) 2 43887599 13553133 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 8) 2 43887599 13553133
    (by decide) (by decide) down5Chunk114 down5Chunk115

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk117 : scan (hit5) (downCost.drop 6) 3 54902274 2538458 = false := by
  change scan (hit5) (11014675 :: downCost.drop 7) 3 54902274 2538458 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 7) 3 54902274 2538458
    (by decide) (by decide) down5Chunk111 down5Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk118 : scan (hit5) (downCost.drop 13) 2 44709420 12731312 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk119 : scan (hit5) (downCost.drop 13) 1 28017368 29423364 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk120 : scan (hit5) (downCost.drop 12) 2 44709420 12731312 = false := by
  change scan (hit5) (16692052 :: downCost.drop 13) 2 44709420 12731312 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 13) 2 44709420 12731312
    (by decide) (by decide) down5Chunk118 down5Chunk119

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk121 : scan (hit5) (downCost.drop 12) 1 28511745 28928987 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk122 : scan (hit5) (downCost.drop 11) 2 44709420 12731312 = false := by
  change scan (hit5) (16197675 :: downCost.drop 12) 2 44709420 12731312 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 12) 2 44709420 12731312
    (by decide) (by decide) down5Chunk120 down5Chunk121

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk123 : scan (hit5) (downCost.drop 11) 1 28770498 28670234 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk124 : scan (hit5) (downCost.drop 10) 2 44709420 12731312 = false := by
  change scan (hit5) (15938922 :: downCost.drop 11) 2 44709420 12731312 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 11) 2 44709420 12731312
    (by decide) (by decide) down5Chunk122 down5Chunk123

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk125 : scan (hit5) (downCost.drop 10) 1 30494999 26945733 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk126 : scan (hit5) (downCost.drop 9) 2 44709420 12731312 = false := by
  change scan (hit5) (14214421 :: downCost.drop 10) 2 44709420 12731312 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 10) 2 44709420 12731312
    (by decide) (by decide) down5Chunk124 down5Chunk125

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk127 : scan (hit5) (downCost.drop 9) 1 32540224 24900508 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk128 : scan (hit5) (downCost.drop 8) 2 44709420 12731312 = false := by
  change scan (hit5) (12169196 :: downCost.drop 9) 2 44709420 12731312 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 9) 2 44709420 12731312
    (by decide) (by decide) down5Chunk126 down5Chunk127

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk129 : scan (hit5) (downCost.drop 8) 1 33299659 24141073 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk130 : scan (hit5) (downCost.drop 7) 2 44709420 12731312 = false := by
  change scan (hit5) (11409761 :: downCost.drop 8) 2 44709420 12731312 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 8) 2 44709420 12731312
    (by decide) (by decide) down5Chunk128 down5Chunk129

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk131 : scan (hit5) (downCost.drop 7) 1 33694745 23745987 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk132 : scan (hit5) (downCost.drop 6) 2 44709420 12731312 = false := by
  change scan (hit5) (11014675 :: downCost.drop 7) 2 44709420 12731312 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 7) 2 44709420 12731312
    (by decide) (by decide) down5Chunk130 down5Chunk131

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk133 : scan (hit5) (downCost.drop 5) 3 54902274 2538458 = false := by
  change scan (hit5) (10192854 :: downCost.drop 6) 3 54902274 2538458 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 6) 3 54902274 2538458
    (by decide) (by decide) down5Chunk117 down5Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk134 : scan (hit5) (downCost.drop 19) 2 46024058 11416674 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk135 : scan (hit5) (downCost.drop 19) 1 26492105 30948627 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk136 : scan (hit5) (downCost.drop 18) 2 46024058 11416674 = false := by
  change scan (hit5) (19531953 :: downCost.drop 19) 2 46024058 11416674 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 19) 2 46024058 11416674
    (by decide) (by decide) down5Chunk134 down5Chunk135

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk137 : scan (hit5) (downCost.drop 18) 1 26791624 30649108 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk138 : scan (hit5) (downCost.drop 17) 2 46024058 11416674 = false := by
  change scan (hit5) (19232434 :: downCost.drop 18) 2 46024058 11416674 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 18) 2 46024058 11416674
    (by decide) (by decide) down5Chunk136 down5Chunk137

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk139 : scan (hit5) (downCost.drop 17) 1 27283077 30157655 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk140 : scan (hit5) (downCost.drop 16) 2 46024058 11416674 = false := by
  change scan (hit5) (18740981 :: downCost.drop 17) 2 46024058 11416674 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 17) 2 46024058 11416674
    (by decide) (by decide) down5Chunk138 down5Chunk139

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk141 : scan (hit5) (downCost.drop 16) 1 27828413 29612319 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk142 : scan (hit5) (downCost.drop 15) 2 46024058 11416674 = false := by
  change scan (hit5) (18195645 :: downCost.drop 16) 2 46024058 11416674 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 16) 2 46024058 11416674
    (by decide) (by decide) down5Chunk140 down5Chunk141

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk143 : scan (hit5) (downCost.drop 15) 1 28022819 29417913 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk144 : scan (hit5) (downCost.drop 14) 2 46024058 11416674 = false := by
  change scan (hit5) (18001239 :: downCost.drop 15) 2 46024058 11416674 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 15) 2 46024058 11416674
    (by decide) (by decide) down5Chunk142 down5Chunk143

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk145 : scan (hit5) (downCost.drop 14) 1 29096070 28344662 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk146 : scan (hit5) (downCost.drop 13) 2 46024058 11416674 = false := by
  change scan (hit5) (16927988 :: downCost.drop 14) 2 46024058 11416674 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 14) 2 46024058 11416674
    (by decide) (by decide) down5Chunk144 down5Chunk145

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk147 : scan (hit5) (downCost.drop 13) 1 29332006 28108726 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk148 : scan (hit5) (downCost.drop 12) 2 46024058 11416674 = false := by
  change scan (hit5) (16692052 :: downCost.drop 13) 2 46024058 11416674 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 13) 2 46024058 11416674
    (by decide) (by decide) down5Chunk146 down5Chunk147

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk149 : scan (hit5) (downCost.drop 12) 1 29826383 27614349 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk150 : scan (hit5) (downCost.drop 11) 2 46024058 11416674 = false := by
  change scan (hit5) (16197675 :: downCost.drop 12) 2 46024058 11416674 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 12) 2 46024058 11416674
    (by decide) (by decide) down5Chunk148 down5Chunk149

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk151 : scan (hit5) (downCost.drop 11) 1 30085136 27355596 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk152 : scan (hit5) (downCost.drop 10) 2 46024058 11416674 = false := by
  change scan (hit5) (15938922 :: downCost.drop 11) 2 46024058 11416674 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 11) 2 46024058 11416674
    (by decide) (by decide) down5Chunk150 down5Chunk151

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk153 : scan (hit5) (downCost.drop 10) 1 31809637 25631095 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk154 : scan (hit5) (downCost.drop 9) 2 46024058 11416674 = false := by
  change scan (hit5) (14214421 :: downCost.drop 10) 2 46024058 11416674 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 10) 2 46024058 11416674
    (by decide) (by decide) down5Chunk152 down5Chunk153

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk155 : scan (hit5) (downCost.drop 9) 1 33854862 23585870 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk156 : scan (hit5) (downCost.drop 8) 2 46024058 11416674 = false := by
  change scan (hit5) (12169196 :: downCost.drop 9) 2 46024058 11416674 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 9) 2 46024058 11416674
    (by decide) (by decide) down5Chunk154 down5Chunk155

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk157 : scan (hit5) (downCost.drop 8) 1 34614297 22826435 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk158 : scan (hit5) (downCost.drop 7) 2 46024058 11416674 = false := by
  change scan (hit5) (11409761 :: downCost.drop 8) 2 46024058 11416674 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 8) 2 46024058 11416674
    (by decide) (by decide) down5Chunk156 down5Chunk157

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk159 : scan (hit5) (downCost.drop 7) 1 35009383 22431349 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk160 : scan (hit5) (downCost.drop 6) 2 46024058 11416674 = false := by
  change scan (hit5) (11014675 :: downCost.drop 7) 2 46024058 11416674 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 7) 2 46024058 11416674
    (by decide) (by decide) down5Chunk158 down5Chunk159

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk161 : scan (hit5) (downCost.drop 6) 1 35831204 21609528 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk162 : scan (hit5) (downCost.drop 5) 2 46024058 11416674 = false := by
  change scan (hit5) (10192854 :: downCost.drop 6) 2 46024058 11416674 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 6) 2 46024058 11416674
    (by decide) (by decide) down5Chunk160 down5Chunk161

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk163 : scan (hit5) (downCost.drop 4) 3 54902274 2538458 = false := by
  change scan (hit5) (8878216 :: downCost.drop 5) 3 54902274 2538458 = false
  exact scan_reassemble (hit5) 8878216 (downCost.drop 5) 3 54902274 2538458
    (by decide) (by decide) down5Chunk133 down5Chunk162

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk164 : scan (hit5) (downCost.drop 19) 2 46484866 10955866 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk165 : scan (hit5) (downCost.drop 19) 1 26952913 30487819 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk166 : scan (hit5) (downCost.drop 18) 2 46484866 10955866 = false := by
  change scan (hit5) (19531953 :: downCost.drop 19) 2 46484866 10955866 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 19) 2 46484866 10955866
    (by decide) (by decide) down5Chunk164 down5Chunk165

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk167 : scan (hit5) (downCost.drop 18) 1 27252432 30188300 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk168 : scan (hit5) (downCost.drop 17) 2 46484866 10955866 = false := by
  change scan (hit5) (19232434 :: downCost.drop 18) 2 46484866 10955866 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 18) 2 46484866 10955866
    (by decide) (by decide) down5Chunk166 down5Chunk167

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk169 : scan (hit5) (downCost.drop 17) 1 27743885 29696847 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk170 : scan (hit5) (downCost.drop 16) 2 46484866 10955866 = false := by
  change scan (hit5) (18740981 :: downCost.drop 17) 2 46484866 10955866 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 17) 2 46484866 10955866
    (by decide) (by decide) down5Chunk168 down5Chunk169

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk171 : scan (hit5) (downCost.drop 16) 1 28289221 29151511 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk172 : scan (hit5) (downCost.drop 15) 2 46484866 10955866 = false := by
  change scan (hit5) (18195645 :: downCost.drop 16) 2 46484866 10955866 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 16) 2 46484866 10955866
    (by decide) (by decide) down5Chunk170 down5Chunk171

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk173 : scan (hit5) (downCost.drop 15) 1 28483627 28957105 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk174 : scan (hit5) (downCost.drop 14) 2 46484866 10955866 = false := by
  change scan (hit5) (18001239 :: downCost.drop 15) 2 46484866 10955866 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 15) 2 46484866 10955866
    (by decide) (by decide) down5Chunk172 down5Chunk173

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk175 : scan (hit5) (downCost.drop 14) 1 29556878 27883854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk176 : scan (hit5) (downCost.drop 13) 2 46484866 10955866 = false := by
  change scan (hit5) (16927988 :: downCost.drop 14) 2 46484866 10955866 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 14) 2 46484866 10955866
    (by decide) (by decide) down5Chunk174 down5Chunk175

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk177 : scan (hit5) (downCost.drop 13) 1 29792814 27647918 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk178 : scan (hit5) (downCost.drop 12) 2 46484866 10955866 = false := by
  change scan (hit5) (16692052 :: downCost.drop 13) 2 46484866 10955866 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 13) 2 46484866 10955866
    (by decide) (by decide) down5Chunk176 down5Chunk177

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk179 : scan (hit5) (downCost.drop 12) 1 30287191 27153541 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk180 : scan (hit5) (downCost.drop 11) 2 46484866 10955866 = false := by
  change scan (hit5) (16197675 :: downCost.drop 12) 2 46484866 10955866 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 12) 2 46484866 10955866
    (by decide) (by decide) down5Chunk178 down5Chunk179

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk181 : scan (hit5) (downCost.drop 11) 1 30545944 26894788 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk182 : scan (hit5) (downCost.drop 10) 2 46484866 10955866 = false := by
  change scan (hit5) (15938922 :: downCost.drop 11) 2 46484866 10955866 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 11) 2 46484866 10955866
    (by decide) (by decide) down5Chunk180 down5Chunk181

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk183 : scan (hit5) (downCost.drop 10) 1 32270445 25170287 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk184 : scan (hit5) (downCost.drop 9) 2 46484866 10955866 = false := by
  change scan (hit5) (14214421 :: downCost.drop 10) 2 46484866 10955866 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 10) 2 46484866 10955866
    (by decide) (by decide) down5Chunk182 down5Chunk183

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk185 : scan (hit5) (downCost.drop 9) 1 34315670 23125062 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk186 : scan (hit5) (downCost.drop 8) 2 46484866 10955866 = false := by
  change scan (hit5) (12169196 :: downCost.drop 9) 2 46484866 10955866 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 9) 2 46484866 10955866
    (by decide) (by decide) down5Chunk184 down5Chunk185

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk187 : scan (hit5) (downCost.drop 8) 1 35075105 22365627 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk188 : scan (hit5) (downCost.drop 7) 2 46484866 10955866 = false := by
  change scan (hit5) (11409761 :: downCost.drop 8) 2 46484866 10955866 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 8) 2 46484866 10955866
    (by decide) (by decide) down5Chunk186 down5Chunk187

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk189 : scan (hit5) (downCost.drop 7) 1 35470191 21970541 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk190 : scan (hit5) (downCost.drop 6) 2 46484866 10955866 = false := by
  change scan (hit5) (11014675 :: downCost.drop 7) 2 46484866 10955866 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 7) 2 46484866 10955866
    (by decide) (by decide) down5Chunk188 down5Chunk189

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk191 : scan (hit5) (downCost.drop 6) 1 36292012 21148720 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk192 : scan (hit5) (downCost.drop 5) 2 46484866 10955866 = false := by
  change scan (hit5) (10192854 :: downCost.drop 6) 2 46484866 10955866 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 6) 2 46484866 10955866
    (by decide) (by decide) down5Chunk190 down5Chunk191

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk193 : scan (hit5) (downCost.drop 5) 1 37606650 19834082 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk194 : scan (hit5) (downCost.drop 4) 2 46484866 10955866 = false := by
  change scan (hit5) (8878216 :: downCost.drop 5) 2 46484866 10955866 = false
  exact scan_reassemble (hit5) 8878216 (downCost.drop 5) 2 46484866 10955866
    (by decide) (by decide) down5Chunk192 down5Chunk193

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk195 : scan (hit5) (downCost.drop 3) 3 54902274 2538458 = false := by
  change scan (hit5) (8417408 :: downCost.drop 4) 3 54902274 2538458 = false
  exact scan_reassemble (hit5) 8417408 (downCost.drop 4) 3 54902274 2538458
    (by decide) (by decide) down5Chunk163 down5Chunk194

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk196 : scan (hit5) (downCost.drop 19) 2 48967047 8473685 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk197 : scan (hit5) (downCost.drop 19) 1 29435094 28005638 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk198 : scan (hit5) (downCost.drop 18) 2 48967047 8473685 = false := by
  change scan (hit5) (19531953 :: downCost.drop 19) 2 48967047 8473685 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 19) 2 48967047 8473685
    (by decide) (by decide) down5Chunk196 down5Chunk197

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk199 : scan (hit5) (downCost.drop 18) 1 29734613 27706119 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk200 : scan (hit5) (downCost.drop 17) 2 48967047 8473685 = false := by
  change scan (hit5) (19232434 :: downCost.drop 18) 2 48967047 8473685 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 18) 2 48967047 8473685
    (by decide) (by decide) down5Chunk198 down5Chunk199

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk201 : scan (hit5) (downCost.drop 17) 1 30226066 27214666 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk202 : scan (hit5) (downCost.drop 16) 2 48967047 8473685 = false := by
  change scan (hit5) (18740981 :: downCost.drop 17) 2 48967047 8473685 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 17) 2 48967047 8473685
    (by decide) (by decide) down5Chunk200 down5Chunk201

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk203 : scan (hit5) (downCost.drop 16) 1 30771402 26669330 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk204 : scan (hit5) (downCost.drop 15) 2 48967047 8473685 = false := by
  change scan (hit5) (18195645 :: downCost.drop 16) 2 48967047 8473685 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 16) 2 48967047 8473685
    (by decide) (by decide) down5Chunk202 down5Chunk203

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk205 : scan (hit5) (downCost.drop 15) 1 30965808 26474924 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk206 : scan (hit5) (downCost.drop 14) 2 48967047 8473685 = false := by
  change scan (hit5) (18001239 :: downCost.drop 15) 2 48967047 8473685 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 15) 2 48967047 8473685
    (by decide) (by decide) down5Chunk204 down5Chunk205

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk207 : scan (hit5) (downCost.drop 14) 1 32039059 25401673 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk208 : scan (hit5) (downCost.drop 13) 2 48967047 8473685 = false := by
  change scan (hit5) (16927988 :: downCost.drop 14) 2 48967047 8473685 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 14) 2 48967047 8473685
    (by decide) (by decide) down5Chunk206 down5Chunk207

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk209 : scan (hit5) (downCost.drop 13) 1 32274995 25165737 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk210 : scan (hit5) (downCost.drop 12) 2 48967047 8473685 = false := by
  change scan (hit5) (16692052 :: downCost.drop 13) 2 48967047 8473685 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 13) 2 48967047 8473685
    (by decide) (by decide) down5Chunk208 down5Chunk209

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk211 : scan (hit5) (downCost.drop 12) 1 32769372 24671360 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk212 : scan (hit5) (downCost.drop 11) 2 48967047 8473685 = false := by
  change scan (hit5) (16197675 :: downCost.drop 12) 2 48967047 8473685 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 12) 2 48967047 8473685
    (by decide) (by decide) down5Chunk210 down5Chunk211

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk213 : scan (hit5) (downCost.drop 11) 1 33028125 24412607 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk214 : scan (hit5) (downCost.drop 10) 2 48967047 8473685 = false := by
  change scan (hit5) (15938922 :: downCost.drop 11) 2 48967047 8473685 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 11) 2 48967047 8473685
    (by decide) (by decide) down5Chunk212 down5Chunk213

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk215 : scan (hit5) (downCost.drop 10) 1 34752626 22688106 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk216 : scan (hit5) (downCost.drop 9) 2 48967047 8473685 = false := by
  change scan (hit5) (14214421 :: downCost.drop 10) 2 48967047 8473685 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 10) 2 48967047 8473685
    (by decide) (by decide) down5Chunk214 down5Chunk215

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk217 : scan (hit5) (downCost.drop 9) 1 36797851 20642881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk218 : scan (hit5) (downCost.drop 8) 2 48967047 8473685 = false := by
  change scan (hit5) (12169196 :: downCost.drop 9) 2 48967047 8473685 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 9) 2 48967047 8473685
    (by decide) (by decide) down5Chunk216 down5Chunk217

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk219 : scan (hit5) (downCost.drop 8) 1 37557286 19883446 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk220 : scan (hit5) (downCost.drop 7) 2 48967047 8473685 = false := by
  change scan (hit5) (11409761 :: downCost.drop 8) 2 48967047 8473685 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 8) 2 48967047 8473685
    (by decide) (by decide) down5Chunk218 down5Chunk219

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk221 : scan (hit5) (downCost.drop 7) 1 37952372 19488360 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk222 : scan (hit5) (downCost.drop 6) 2 48967047 8473685 = false := by
  change scan (hit5) (11014675 :: downCost.drop 7) 2 48967047 8473685 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 7) 2 48967047 8473685
    (by decide) (by decide) down5Chunk220 down5Chunk221

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk223 : scan (hit5) (downCost.drop 6) 1 38774193 18666539 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk224 : scan (hit5) (downCost.drop 5) 2 48967047 8473685 = false := by
  change scan (hit5) (10192854 :: downCost.drop 6) 2 48967047 8473685 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 6) 2 48967047 8473685
    (by decide) (by decide) down5Chunk222 down5Chunk223

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk225 : scan (hit5) (downCost.drop 5) 1 40088831 17351901 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk226 : scan (hit5) (downCost.drop 4) 2 48967047 8473685 = false := by
  change scan (hit5) (8878216 :: downCost.drop 5) 2 48967047 8473685 = false
  exact scan_reassemble (hit5) 8878216 (downCost.drop 5) 2 48967047 8473685
    (by decide) (by decide) down5Chunk224 down5Chunk225

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk227 : scan (hit5) (downCost.drop 4) 1 40549639 16891093 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk228 : scan (hit5) (downCost.drop 3) 2 48967047 8473685 = false := by
  change scan (hit5) (8417408 :: downCost.drop 4) 2 48967047 8473685 = false
  exact scan_reassemble (hit5) 8417408 (downCost.drop 4) 2 48967047 8473685
    (by decide) (by decide) down5Chunk226 down5Chunk227

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk229 : scan (hit5) (downCost.drop 2) 3 54902274 2538458 = false := by
  change scan (hit5) (5935227 :: downCost.drop 3) 3 54902274 2538458 = false
  exact scan_reassemble (hit5) 5935227 (downCost.drop 3) 3 54902274 2538458
    (by decide) (by decide) down5Chunk195 down5Chunk228

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk230 : scan (hit5) (downCost.drop 19) 2 50605982 6834750 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk231 : scan (hit5) (downCost.drop 19) 1 31074029 26366703 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk232 : scan (hit5) (downCost.drop 18) 2 50605982 6834750 = false := by
  change scan (hit5) (19531953 :: downCost.drop 19) 2 50605982 6834750 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 19) 2 50605982 6834750
    (by decide) (by decide) down5Chunk230 down5Chunk231

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk233 : scan (hit5) (downCost.drop 18) 1 31373548 26067184 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk234 : scan (hit5) (downCost.drop 17) 2 50605982 6834750 = false := by
  change scan (hit5) (19232434 :: downCost.drop 18) 2 50605982 6834750 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 18) 2 50605982 6834750
    (by decide) (by decide) down5Chunk232 down5Chunk233

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk235 : scan (hit5) (downCost.drop 17) 1 31865001 25575731 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk236 : scan (hit5) (downCost.drop 16) 2 50605982 6834750 = false := by
  change scan (hit5) (18740981 :: downCost.drop 17) 2 50605982 6834750 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 17) 2 50605982 6834750
    (by decide) (by decide) down5Chunk234 down5Chunk235

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk237 : scan (hit5) (downCost.drop 16) 1 32410337 25030395 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk238 : scan (hit5) (downCost.drop 15) 2 50605982 6834750 = false := by
  change scan (hit5) (18195645 :: downCost.drop 16) 2 50605982 6834750 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 16) 2 50605982 6834750
    (by decide) (by decide) down5Chunk236 down5Chunk237

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk239 : scan (hit5) (downCost.drop 15) 1 32604743 24835989 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk240 : scan (hit5) (downCost.drop 14) 2 50605982 6834750 = false := by
  change scan (hit5) (18001239 :: downCost.drop 15) 2 50605982 6834750 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 15) 2 50605982 6834750
    (by decide) (by decide) down5Chunk238 down5Chunk239

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk241 : scan (hit5) (downCost.drop 14) 1 33677994 23762738 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk242 : scan (hit5) (downCost.drop 13) 2 50605982 6834750 = false := by
  change scan (hit5) (16927988 :: downCost.drop 14) 2 50605982 6834750 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 14) 2 50605982 6834750
    (by decide) (by decide) down5Chunk240 down5Chunk241

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk243 : scan (hit5) (downCost.drop 13) 1 33913930 23526802 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk244 : scan (hit5) (downCost.drop 12) 2 50605982 6834750 = false := by
  change scan (hit5) (16692052 :: downCost.drop 13) 2 50605982 6834750 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 13) 2 50605982 6834750
    (by decide) (by decide) down5Chunk242 down5Chunk243

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk245 : scan (hit5) (downCost.drop 12) 1 34408307 23032425 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk246 : scan (hit5) (downCost.drop 11) 2 50605982 6834750 = false := by
  change scan (hit5) (16197675 :: downCost.drop 12) 2 50605982 6834750 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 12) 2 50605982 6834750
    (by decide) (by decide) down5Chunk244 down5Chunk245

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk247 : scan (hit5) (downCost.drop 11) 1 34667060 22773672 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk248 : scan (hit5) (downCost.drop 10) 2 50605982 6834750 = false := by
  change scan (hit5) (15938922 :: downCost.drop 11) 2 50605982 6834750 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 11) 2 50605982 6834750
    (by decide) (by decide) down5Chunk246 down5Chunk247

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk249 : scan (hit5) (downCost.drop 10) 1 36391561 21049171 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk250 : scan (hit5) (downCost.drop 9) 2 50605982 6834750 = false := by
  change scan (hit5) (14214421 :: downCost.drop 10) 2 50605982 6834750 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 10) 2 50605982 6834750
    (by decide) (by decide) down5Chunk248 down5Chunk249

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk251 : scan (hit5) (downCost.drop 9) 1 38436786 19003946 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk252 : scan (hit5) (downCost.drop 8) 2 50605982 6834750 = false := by
  change scan (hit5) (12169196 :: downCost.drop 9) 2 50605982 6834750 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 9) 2 50605982 6834750
    (by decide) (by decide) down5Chunk250 down5Chunk251

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk253 : scan (hit5) (downCost.drop 8) 1 39196221 18244511 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk254 : scan (hit5) (downCost.drop 7) 2 50605982 6834750 = false := by
  change scan (hit5) (11409761 :: downCost.drop 8) 2 50605982 6834750 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 8) 2 50605982 6834750
    (by decide) (by decide) down5Chunk252 down5Chunk253

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk255 : scan (hit5) (downCost.drop 7) 1 39591307 17849425 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk256 : scan (hit5) (downCost.drop 6) 2 50605982 6834750 = false := by
  change scan (hit5) (11014675 :: downCost.drop 7) 2 50605982 6834750 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 7) 2 50605982 6834750
    (by decide) (by decide) down5Chunk254 down5Chunk255

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk257 : scan (hit5) (downCost.drop 6) 1 40413128 17027604 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk258 : scan (hit5) (downCost.drop 5) 2 50605982 6834750 = false := by
  change scan (hit5) (10192854 :: downCost.drop 6) 2 50605982 6834750 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 6) 2 50605982 6834750
    (by decide) (by decide) down5Chunk256 down5Chunk257

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk259 : scan (hit5) (downCost.drop 5) 1 41727766 15712966 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk260 : scan (hit5) (downCost.drop 4) 2 50605982 6834750 = false := by
  change scan (hit5) (8878216 :: downCost.drop 5) 2 50605982 6834750 = false
  exact scan_reassemble (hit5) 8878216 (downCost.drop 5) 2 50605982 6834750
    (by decide) (by decide) down5Chunk258 down5Chunk259

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk261 : scan (hit5) (downCost.drop 4) 1 42188574 15252158 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk262 : scan (hit5) (downCost.drop 3) 2 50605982 6834750 = false := by
  change scan (hit5) (8417408 :: downCost.drop 4) 2 50605982 6834750 = false
  exact scan_reassemble (hit5) 8417408 (downCost.drop 4) 2 50605982 6834750
    (by decide) (by decide) down5Chunk260 down5Chunk261

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk263 : scan (hit5) (downCost.drop 3) 1 44670755 12769977 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk264 : scan (hit5) (downCost.drop 2) 2 50605982 6834750 = false := by
  change scan (hit5) (5935227 :: downCost.drop 3) 2 50605982 6834750 = false
  exact scan_reassemble (hit5) 5935227 (downCost.drop 3) 2 50605982 6834750
    (by decide) (by decide) down5Chunk262 down5Chunk263

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk265 : scan (hit5) (downCost.drop 1) 3 54902274 2538458 = false := by
  change scan (hit5) (4296292 :: downCost.drop 2) 3 54902274 2538458 = false
  exact scan_reassemble (hit5) 4296292 (downCost.drop 2) 3 54902274 2538458
    (by decide) (by decide) down5Chunk229 down5Chunk264

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 4 57440732 0 = false := by
  change scan (hit5) (2538458 :: downCost.drop 1) 4 57440732 0 = false
  exact scan_reassemble (hit5) 2538458 (downCost.drop 1) 4 57440732 0
    (by decide) (by decide) down5Chunk106 down5Chunk265

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=4) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 239717577 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 239717577 90030104 4 5 21187385 32589372 downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([2538458,4296292,5935227,8417408] : List ℕ).toFinset downCost.toFinset 4 8417408 21187385
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([2057329,3505246,4252781,8235293,14538723] : List ℕ).toFinset upCost.toFinset 5 14538723 32589372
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1.H2 := SparseExchangePoints.answer
