import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def hit6 (q : ℕ) : Bool := (if q < 17914053 then (if q < 14766374 then (if q < 13691820 then (if q < 13227031 then (if q < 12786621 then (if q < 12682565 then (if q < 12618321 then (if q < 12617233 then (q == 12570922) else (q == 12617233)) else (if q < 12657653 then (q == 12618321) else (q == 12657653))) else (if q < 12726361 then (if q < 12717913 then (q == 12682565) else (q == 12717913)) else (if q < 12742825 then (q == 12726361) else (q == 12742825)))) else (if q < 12944285 then (if q < 12901451 then (if q < 12884025 then (q == 12786621) else (q == 12884025)) else (if q < 12917805 then (q == 12901451) else (q == 12917805))) else (if q < 13035711 then (if q < 12946374 then (q == 12944285) else (q == 12946374)) else (if q < 13069367 then (q == 13035711) else (if q < 13086116 then (q == 13069367) else (q == 13086116)))))) else (if q < 13378717 then (if q < 13318457 then (if q < 13274430 then (if q < 13243780 then (q == 13227031) else (q == 13243780)) else (if q < 13300564 then (q == 13274430) else (q == 13300564))) else (if q < 13355423 then (if q < 13338674 then (q == 13318457) else (q == 13338674)) else (if q < 13364768 then (q == 13355423) else (q == 13364768)))) else (if q < 13557560 then (if q < 13492972 then (if q < 13490360 then (q == 13378717) else (q == 13490360)) else (if q < 13509721 then (q == 13492972) else (q == 13509721))) else (if q < 13617761 then (if q < 13583310 then (q == 13557560) else (q == 13583310)) else (if q < 13665340 then (q == 13617761) else (if q < 13667952 then (q == 13665340) else (q == 13667952))))))) else (if q < 14239419 then (if q < 13913839 then (if q < 13819638 then (if q < 13769447 then (if q < 13752698 then (q == 13691820) else (q == 13752698)) else (if q < 13800297 then (q == 13769447) else (q == 13800297))) else (if q < 13861175 then (if q < 13823501 then (q == 13819638) else (q == 13823501)) else (if q < 13896413 then (q == 13861175) else (q == 13896413)))) else (if q < 13998481 then (if q < 13974566 then (if q < 13956673 then (q == 13913839) else (q == 13956673)) else (if q < 13991315 then (q == 13974566) else (q == 13991315))) else (if q < 14052193 then (if q < 14048099 then (q == 13998481) else (q == 14048099)) else (if q < 14105570 then (q == 14052193) else (if q < 14165830 then (q == 14105570) else (q == 14165830)))))) else (if q < 14475747 then (if q < 14330845 then (if q < 14256168 then (if q < 14240507 then (q == 14239419) else (q == 14240507)) else (if q < 14257256 then (q == 14256168) else (q == 14257256))) else (if q < 14391105 then (if q < 14365296 then (q == 14330845) else (q == 14365296)) else (if q < 14415487 then (q == 14391105) else (if q < 14425556 then (q == 14415487) else (q == 14425556))))) else (if q < 14584224 then (if q < 14534033 then (if q < 14517284 then (q == 14475747) else (q == 14517284)) else (if q < 14569948 then (q == 14534033) else (q == 14569948))) else (if q < 14668970 then (if q < 14608710 then (q == 14584224) else (q == 14608710)) else (if q < 14704208 then (q == 14668970) else (if q < 14708302 then (q == 14704208) else (q == 14708302)))))))) else (if q < 16223159 then (if q < 15439232 then (if q < 15001614 then (if q < 14843950 then (if q < 14812685 then (if q < 14800154 then (q == 14766374) else (q == 14800154)) else (if q < 14826634 then (q == 14812685) else (q == 14826634))) else (if q < 14951039 then (if q < 14913365 then (q == 14843950) else (q == 14913365)) else (if q < 14986954 then (q == 14951039) else (q == 14986954)))) else (if q < 15267555 then (if q < 15113257 then (if q < 15003703 then (q == 15001614) else (q == 15003703)) else (if q < 15264819 then (q == 15113257) else (q == 15264819))) else (if q < 15331759 then (if q < 15281568 then (q == 15267555) else (q == 15281568)) else (if q < 15396003 then (q == 15331759) else (if q < 15422483 then (q == 15396003) else (q == 15422483)))))) else (if q < 15839022 then (if q < 15550301 then (if q < 15500110 then (if q < 15456263 then (q == 15439232) else (q == 15456263)) else (if q < 15547689 then (q == 15500110) else (q == 15547689))) else (if q < 15749149 then (if q < 15574169 then (q == 15550301) else (q == 15574169)) else (if q < 15778762 then (q == 15749149) else (if q < 15810027 then (q == 15778762) else (q == 15810027))))) else (if q < 16014002 then (if q < 15880830 then (if q < 15863404 then (q == 15839022) else (q == 15863404)) else (if q < 15923664 then (q == 15880830) else (q == 15923664))) else (if q < 16156219 then (if q < 16015090 then (q == 16014002) else (q == 16015090)) else (if q < 16203798 then (q == 16156219) else (if q < 16206410 then (q == 16203798) else (q == 16206410))))))) else (if q < 16779676 then (if q < 16466136 then (if q < 16307905 then (if q < 16291867 then (if q < 16247645 then (q == 16223159) else (q == 16247645)) else (if q < 16297836 then (q == 16291867) else (q == 16297836))) else (if q < 16434871 then (if q < 16358096 then (q == 16307905) else (q == 16358096)) else (if q < 16451620 then (q == 16434871) else (q == 16451620)))) else (if q < 16586557 then (if q < 16536939 then (if q < 16482885 then (q == 16466136) else (q == 16482885)) else (if q < 16574613 then (q == 16536939) else (q == 16574613))) else (if q < 16708873 then (if q < 16671199 then (q == 16586557) else (q == 16671199)) else (if q < 16726299 then (q == 16708873) else (if q < 16761537 then (q == 16726299) else (q == 16761537)))))) else (if q < 17322148 then (if q < 16970694 then (if q < 16903754 then (if q < 16883963 then (q == 16779676) else (q == 16883963)) else (if q < 16953945 then (q == 16903754) else (q == 16953945))) else (if q < 17039402 then (if q < 16995606 then (q == 16970694) else (q == 16995606)) else (if q < 17197066 then (q == 17039402) else (if q < 17257944 then (q == 17197066) else (q == 17257944))))) else (if q < 17631498 then (if q < 17479812 then (if q < 17382408 then (q == 17322148) else (q == 17382408)) else (if q < 17540072 then (q == 17479812) else (q == 17540072))) else (if q < 17745753 then (if q < 17651715 then (q == 17631498) else (q == 17651715)) else (if q < 17806013 then (q == 17745753) else (if q < 17896351 then (q == 17806013) else (q == 17896351))))))))) else (if q < 22601266 then (if q < 19796402 then (if q < 18591222 then (if q < 18287607 then (if q < 18065739 then (if q < 17980993 then (if q < 17930802 then (q == 17914053) else (q == 17930802)) else (if q < 18005479 then (q == 17980993) else (q == 18005479))) else (if q < 18209454 then (if q < 18174216 then (q == 18065739) else (q == 18174216)) else (if q < 18213548 then (q == 18209454) else (q == 18213548)))) else (if q < 18401862 then (if q < 18348485 then (if q < 18347808 then (q == 18287607) else (q == 18347808)) else (if q < 18365234 then (q == 18348485) else (q == 18365234))) else (if q < 18492200 then (if q < 18418611 then (q == 18401862) else (q == 18418611)) else (if q < 18552460 then (q == 18492200) else (if q < 18553548 then (q == 18552460) else (q == 18553548)))))) else (if q < 18961083 then (if q < 18728528 then (if q < 18661588 then (if q < 18643886 then (q == 18591222) else (q == 18643886)) else (if q < 18678337 then (q == 18661588) else (q == 18678337))) else (if q < 18830325 then (if q < 18770065 then (q == 18728528) else (q == 18770065)) else (if q < 18921751 then (q == 18830325) else (q == 18921751)))) else (if q < 19264080 then (if q < 19079415 then (if q < 19021343 then (q == 18961083) else (q == 19021343)) else (if q < 19247331 then (q == 19079415) else (q == 19247331))) else (if q < 19577860 then (if q < 19299995 then (q == 19264080) else (q == 19299995)) else (if q < 19709044 then (q == 19577860) else (if q < 19735524 then (q == 19709044) else (q == 19735524))))))) else (if q < 20779177 then (if q < 20409000 then (if q < 20091803 then (if q < 19863342 then (if q < 19813151 then (q == 19796402) else (q == 19813151)) else (if q < 19971382 then (q == 19863342) else (q == 19971382))) else (if q < 20176445 then (if q < 20123068 then (q == 20091803) else (q == 20123068)) else (if q < 20230157 then (q == 20176445) else (q == 20230157)))) else (if q < 20543937 then (if q < 20469260 then (if q < 20459191 then (q == 20409000) else (q == 20459191)) else (if q < 20519451 then (q == 20469260) else (q == 20519451))) else (if q < 20610877 then (if q < 20560686 then (q == 20543937) else (q == 20560686)) else (if q < 20718917 then (q == 20610877) else (if q < 20747912 then (q == 20718917) else (q == 20747912)))))) else (if q < 21792853 then (if q < 21216795 then (if q < 20887654 then (if q < 20886266 then (q == 20779177) else (q == 20886266)) else (if q < 21021914 then (q == 20887654) else (q == 21021914))) else (if q < 21304660 then (if q < 21266986 then (q == 21216795) else (q == 21266986)) else (if q < 21570985 then (q == 21304660) else (if q < 21635189 then (q == 21570985) else (q == 21635189))))) else (if q < 22166834 then (if q < 21987991 then (if q < 21853731 then (q == 21792853) else (q == 21853731)) else (if q < 22058794 then (q == 21987991) else (q == 22058794))) else (if q < 22318520 then (if q < 22227094 then (q == 22166834) else (q == 22227094)) else (if q < 22509840 then (q == 22318520) else (if q < 22526589 then (q == 22509840) else (q == 22526589)))))))) else (if q < 26762621 then (if q < 24284423 then (if q < 22943595 then (if q < 22714903 then (if q < 22660849 then (if q < 22644100 then (q == 22601266) else (q == 22644100)) else (if q < 22661526 then (q == 22660849) else (q == 22661526))) else (if q < 22805241 then (if q < 22752577 then (q == 22714903) else (q == 22752577)) else (if q < 22904263 then (q == 22805241) else (q == 22904263)))) else (if q < 23274124 then (if q < 23083106 then (if q < 22974629 then (q == 22943595) else (q == 22974629)) else (if q < 23257375 then (q == 23083106) else (q == 23257375))) else (if q < 23560372 then (if q < 23500112 then (q == 23274124) else (q == 23500112)) else (if q < 24049183 then (q == 23560372) else (if q < 24109443 then (q == 24049183) else (q == 24109443)))))) else (if q < 25031958 then (if q < 24701429 then (if q < 24526449 then (if q < 24391512 then (q == 24284423) else (q == 24391512)) else (if q < 24543198 then (q == 24526449) else (q == 24543198))) else (if q < 24722041 then (if q < 24705292 then (q == 24701429) else (q == 24705292)) else (if q < 24772232 then (q == 24722041) else (if q < 24856978 then (q == 24772232) else (q == 24856978))))) else (if q < 26149346 then (if q < 25199307 then (if q < 25139047 then (q == 25031958) else (q == 25139047)) else (if q < 25617701 then (q == 25199307) else (q == 25617701))) else (if q < 26301032 then (if q < 26166772 then (q == 26149346) else (q == 26166772)) else (if q < 26479875 then (q == 26301032) else (if q < 26583778 then (q == 26479875) else (q == 26583778))))))) else (if q < 29018333 then (if q < 27570416 then (if q < 26957141 then (if q < 26896881 then (if q < 26822881 then (q == 26762621) else (q == 26822881)) else (if q < 26914307 then (q == 26896881) else (q == 26914307))) else (if q < 27239887 then (if q < 27065618 then (q == 26957141) else (q == 27065618)) else (if q < 27256636 then (q == 27239887) else (q == 27256636)))) else (if q < 28687804 then (if q < 28031695 then (if q < 27813153 then (q == 27570416) else (q == 27813153)) else (if q < 28362224 then (q == 28031695) else (q == 28362224))) else (if q < 28779230 then (if q < 28704553 then (q == 28687804) else (q == 28704553)) else (if q < 28839490 then (q == 28779230) else (if q < 29014470 then (q == 28839490) else (q == 29014470)))))) else (if q < 31552928 then (if q < 30745133 then (if q < 29452088 then (if q < 29435339 then (q == 29018333) else (q == 29435339)) else (if q < 30462387 then (q == 29452088) else (q == 30462387))) else (if q < 31075662 then (if q < 30896819 then (q == 30745133) else (q == 30896819)) else (if q < 31209922 then (q == 31075662) else (if q < 31492668 then (q == 31209922) else (q == 31492668))))) else (if q < 33092271 then (if q < 32940585 then (if q < 32344736 then (q == 31552928) else (q == 32344736)) else (if q < 33000845 then (q == 32940585) else (q == 33000845))) else (if q < 35058174 then (if q < 33748380 then (q == 33092271) else (q == 33748380)) else (if q < 35805709 then (q == 35058174) else (if q < 37253626 then (q == 35805709) else (q == 37253626))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up6 : scan (rejectedDemand queries 144494007 12541154 hit6) (upCost.drop 0) 6 63848163 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk0 : scan (hit6) (downCost.drop 9) 3 37253626 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk1 : scan (hit6) (downCost.drop 9) 2 27475389 9778237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk2 : scan (hit6) (downCost.drop 8) 3 37253626 0 = false := by
  change scan (hit6) (9778237 :: downCost.drop 9) 3 37253626 0 = false
  exact scan_reassemble (hit6) 9778237 (downCost.drop 9) 3 37253626 0
    (by decide) (by decide) down6Chunk0 down6Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk3 : scan (hit6) (downCost.drop 8) 2 27669795 9583831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk4 : scan (hit6) (downCost.drop 7) 3 37253626 0 = false := by
  change scan (hit6) (9583831 :: downCost.drop 8) 3 37253626 0 = false
  exact scan_reassemble (hit6) 9583831 (downCost.drop 8) 3 37253626 0
    (by decide) (by decide) down6Chunk2 down6Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk5 : scan (hit6) (downCost.drop 12) 2 28743046 8510580 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk6 : scan (hit6) (downCost.drop 12) 1 17628501 19625125 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk7 : scan (hit6) (downCost.drop 11) 2 28743046 8510580 = false := by
  change scan (hit6) (11114545 :: downCost.drop 12) 2 28743046 8510580 = false
  exact scan_reassemble (hit6) 11114545 (downCost.drop 12) 2 28743046 8510580
    (by decide) (by decide) down6Chunk5 down6Chunk6

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk8 : scan (hit6) (downCost.drop 11) 1 17928020 19325606 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk9 : scan (hit6) (downCost.drop 10) 2 28743046 8510580 = false := by
  change scan (hit6) (10815026 :: downCost.drop 11) 2 28743046 8510580 = false
  exact scan_reassemble (hit6) 10815026 (downCost.drop 11) 2 28743046 8510580
    (by decide) (by decide) down6Chunk7 down6Chunk8

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk10 : scan (hit6) (downCost.drop 10) 1 18419473 18834153 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk11 : scan (hit6) (downCost.drop 9) 2 28743046 8510580 = false := by
  change scan (hit6) (10323573 :: downCost.drop 10) 2 28743046 8510580 = false
  exact scan_reassemble (hit6) 10323573 (downCost.drop 10) 2 28743046 8510580
    (by decide) (by decide) down6Chunk9 down6Chunk10

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk12 : scan (hit6) (downCost.drop 9) 1 18964809 18288817 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk13 : scan (hit6) (downCost.drop 8) 2 28743046 8510580 = false := by
  change scan (hit6) (9778237 :: downCost.drop 9) 2 28743046 8510580 = false
  exact scan_reassemble (hit6) 9778237 (downCost.drop 9) 2 28743046 8510580
    (by decide) (by decide) down6Chunk11 down6Chunk12

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk14 : scan (hit6) (downCost.drop 8) 1 19159215 18094411 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk15 : scan (hit6) (downCost.drop 7) 2 28743046 8510580 = false := by
  change scan (hit6) (9583831 :: downCost.drop 8) 2 28743046 8510580 = false
  exact scan_reassemble (hit6) 9583831 (downCost.drop 8) 2 28743046 8510580
    (by decide) (by decide) down6Chunk13 down6Chunk14

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk16 : scan (hit6) (downCost.drop 6) 3 37253626 0 = false := by
  change scan (hit6) (8510580 :: downCost.drop 7) 3 37253626 0 = false
  exact scan_reassemble (hit6) 8510580 (downCost.drop 7) 3 37253626 0
    (by decide) (by decide) down6Chunk4 down6Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk17 : scan (hit6) (downCost.drop 12) 2 28978982 8274644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk18 : scan (hit6) (downCost.drop 12) 1 17864437 19389189 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk19 : scan (hit6) (downCost.drop 11) 2 28978982 8274644 = false := by
  change scan (hit6) (11114545 :: downCost.drop 12) 2 28978982 8274644 = false
  exact scan_reassemble (hit6) 11114545 (downCost.drop 12) 2 28978982 8274644
    (by decide) (by decide) down6Chunk17 down6Chunk18

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk20 : scan (hit6) (downCost.drop 11) 1 18163956 19089670 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk21 : scan (hit6) (downCost.drop 10) 2 28978982 8274644 = false := by
  change scan (hit6) (10815026 :: downCost.drop 11) 2 28978982 8274644 = false
  exact scan_reassemble (hit6) 10815026 (downCost.drop 11) 2 28978982 8274644
    (by decide) (by decide) down6Chunk19 down6Chunk20

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk22 : scan (hit6) (downCost.drop 10) 1 18655409 18598217 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk23 : scan (hit6) (downCost.drop 9) 2 28978982 8274644 = false := by
  change scan (hit6) (10323573 :: downCost.drop 10) 2 28978982 8274644 = false
  exact scan_reassemble (hit6) 10323573 (downCost.drop 10) 2 28978982 8274644
    (by decide) (by decide) down6Chunk21 down6Chunk22

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk24 : scan (hit6) (downCost.drop 9) 1 19200745 18052881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk25 : scan (hit6) (downCost.drop 8) 2 28978982 8274644 = false := by
  change scan (hit6) (9778237 :: downCost.drop 9) 2 28978982 8274644 = false
  exact scan_reassemble (hit6) 9778237 (downCost.drop 9) 2 28978982 8274644
    (by decide) (by decide) down6Chunk23 down6Chunk24

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk26 : scan (hit6) (downCost.drop 8) 1 19395151 17858475 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk27 : scan (hit6) (downCost.drop 7) 2 28978982 8274644 = false := by
  change scan (hit6) (9583831 :: downCost.drop 8) 2 28978982 8274644 = false
  exact scan_reassemble (hit6) 9583831 (downCost.drop 8) 2 28978982 8274644
    (by decide) (by decide) down6Chunk25 down6Chunk26

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk28 : scan (hit6) (downCost.drop 7) 1 20468402 16785224 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk29 : scan (hit6) (downCost.drop 6) 2 28978982 8274644 = false := by
  change scan (hit6) (8510580 :: downCost.drop 7) 2 28978982 8274644 = false
  exact scan_reassemble (hit6) 8510580 (downCost.drop 7) 2 28978982 8274644
    (by decide) (by decide) down6Chunk27 down6Chunk28

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk30 : scan (hit6) (downCost.drop 5) 3 37253626 0 = false := by
  change scan (hit6) (8274644 :: downCost.drop 6) 3 37253626 0 = false
  exact scan_reassemble (hit6) 8274644 (downCost.drop 6) 3 37253626 0
    (by decide) (by decide) down6Chunk16 down6Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk31 : scan (hit6) (downCost.drop 12) 2 29473359 7780267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk32 : scan (hit6) (downCost.drop 12) 1 18358814 18894812 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk33 : scan (hit6) (downCost.drop 11) 2 29473359 7780267 = false := by
  change scan (hit6) (11114545 :: downCost.drop 12) 2 29473359 7780267 = false
  exact scan_reassemble (hit6) 11114545 (downCost.drop 12) 2 29473359 7780267
    (by decide) (by decide) down6Chunk31 down6Chunk32

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk34 : scan (hit6) (downCost.drop 11) 1 18658333 18595293 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk35 : scan (hit6) (downCost.drop 10) 2 29473359 7780267 = false := by
  change scan (hit6) (10815026 :: downCost.drop 11) 2 29473359 7780267 = false
  exact scan_reassemble (hit6) 10815026 (downCost.drop 11) 2 29473359 7780267
    (by decide) (by decide) down6Chunk33 down6Chunk34

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk36 : scan (hit6) (downCost.drop 10) 1 19149786 18103840 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk37 : scan (hit6) (downCost.drop 9) 2 29473359 7780267 = false := by
  change scan (hit6) (10323573 :: downCost.drop 10) 2 29473359 7780267 = false
  exact scan_reassemble (hit6) 10323573 (downCost.drop 10) 2 29473359 7780267
    (by decide) (by decide) down6Chunk35 down6Chunk36

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk38 : scan (hit6) (downCost.drop 9) 1 19695122 17558504 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk39 : scan (hit6) (downCost.drop 8) 2 29473359 7780267 = false := by
  change scan (hit6) (9778237 :: downCost.drop 9) 2 29473359 7780267 = false
  exact scan_reassemble (hit6) 9778237 (downCost.drop 9) 2 29473359 7780267
    (by decide) (by decide) down6Chunk37 down6Chunk38

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk40 : scan (hit6) (downCost.drop 8) 1 19889528 17364098 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk41 : scan (hit6) (downCost.drop 7) 2 29473359 7780267 = false := by
  change scan (hit6) (9583831 :: downCost.drop 8) 2 29473359 7780267 = false
  exact scan_reassemble (hit6) 9583831 (downCost.drop 8) 2 29473359 7780267
    (by decide) (by decide) down6Chunk39 down6Chunk40

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk42 : scan (hit6) (downCost.drop 7) 1 20962779 16290847 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk43 : scan (hit6) (downCost.drop 6) 2 29473359 7780267 = false := by
  change scan (hit6) (8510580 :: downCost.drop 7) 2 29473359 7780267 = false
  exact scan_reassemble (hit6) 8510580 (downCost.drop 7) 2 29473359 7780267
    (by decide) (by decide) down6Chunk41 down6Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk44 : scan (hit6) (downCost.drop 6) 1 21198715 16054911 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk45 : scan (hit6) (downCost.drop 5) 2 29473359 7780267 = false := by
  change scan (hit6) (8274644 :: downCost.drop 6) 2 29473359 7780267 = false
  exact scan_reassemble (hit6) 8274644 (downCost.drop 6) 2 29473359 7780267
    (by decide) (by decide) down6Chunk43 down6Chunk44

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk46 : scan (hit6) (downCost.drop 4) 3 37253626 0 = false := by
  change scan (hit6) (7780267 :: downCost.drop 5) 3 37253626 0 = false
  exact scan_reassemble (hit6) 7780267 (downCost.drop 5) 3 37253626 0
    (by decide) (by decide) down6Chunk30 down6Chunk45

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk47 : scan (hit6) (downCost.drop 12) 2 29732112 7521514 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk48 : scan (hit6) (downCost.drop 12) 1 18617567 18636059 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk49 : scan (hit6) (downCost.drop 11) 2 29732112 7521514 = false := by
  change scan (hit6) (11114545 :: downCost.drop 12) 2 29732112 7521514 = false
  exact scan_reassemble (hit6) 11114545 (downCost.drop 12) 2 29732112 7521514
    (by decide) (by decide) down6Chunk47 down6Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk50 : scan (hit6) (downCost.drop 11) 1 18917086 18336540 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk51 : scan (hit6) (downCost.drop 10) 2 29732112 7521514 = false := by
  change scan (hit6) (10815026 :: downCost.drop 11) 2 29732112 7521514 = false
  exact scan_reassemble (hit6) 10815026 (downCost.drop 11) 2 29732112 7521514
    (by decide) (by decide) down6Chunk49 down6Chunk50

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk52 : scan (hit6) (downCost.drop 10) 1 19408539 17845087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk53 : scan (hit6) (downCost.drop 9) 2 29732112 7521514 = false := by
  change scan (hit6) (10323573 :: downCost.drop 10) 2 29732112 7521514 = false
  exact scan_reassemble (hit6) 10323573 (downCost.drop 10) 2 29732112 7521514
    (by decide) (by decide) down6Chunk51 down6Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk54 : scan (hit6) (downCost.drop 9) 1 19953875 17299751 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk55 : scan (hit6) (downCost.drop 8) 2 29732112 7521514 = false := by
  change scan (hit6) (9778237 :: downCost.drop 9) 2 29732112 7521514 = false
  exact scan_reassemble (hit6) 9778237 (downCost.drop 9) 2 29732112 7521514
    (by decide) (by decide) down6Chunk53 down6Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk56 : scan (hit6) (downCost.drop 8) 1 20148281 17105345 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk57 : scan (hit6) (downCost.drop 7) 2 29732112 7521514 = false := by
  change scan (hit6) (9583831 :: downCost.drop 8) 2 29732112 7521514 = false
  exact scan_reassemble (hit6) 9583831 (downCost.drop 8) 2 29732112 7521514
    (by decide) (by decide) down6Chunk55 down6Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk58 : scan (hit6) (downCost.drop 7) 1 21221532 16032094 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk59 : scan (hit6) (downCost.drop 6) 2 29732112 7521514 = false := by
  change scan (hit6) (8510580 :: downCost.drop 7) 2 29732112 7521514 = false
  exact scan_reassemble (hit6) 8510580 (downCost.drop 7) 2 29732112 7521514
    (by decide) (by decide) down6Chunk57 down6Chunk58

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk60 : scan (hit6) (downCost.drop 6) 1 21457468 15796158 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk61 : scan (hit6) (downCost.drop 5) 2 29732112 7521514 = false := by
  change scan (hit6) (8274644 :: downCost.drop 6) 2 29732112 7521514 = false
  exact scan_reassemble (hit6) 8274644 (downCost.drop 6) 2 29732112 7521514
    (by decide) (by decide) down6Chunk59 down6Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk62 : scan (hit6) (downCost.drop 5) 1 21951845 15301781 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk63 : scan (hit6) (downCost.drop 4) 2 29732112 7521514 = false := by
  change scan (hit6) (7780267 :: downCost.drop 5) 2 29732112 7521514 = false
  exact scan_reassemble (hit6) 7780267 (downCost.drop 5) 2 29732112 7521514
    (by decide) (by decide) down6Chunk61 down6Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk64 : scan (hit6) (downCost.drop 3) 3 37253626 0 = false := by
  change scan (hit6) (7521514 :: downCost.drop 4) 3 37253626 0 = false
  exact scan_reassemble (hit6) 7521514 (downCost.drop 4) 3 37253626 0
    (by decide) (by decide) down6Chunk46 down6Chunk63

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk65 : scan (hit6) (downCost.drop 12) 2 31456613 5797013 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk66 : scan (hit6) (downCost.drop 12) 1 20342068 16911558 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk67 : scan (hit6) (downCost.drop 11) 2 31456613 5797013 = false := by
  change scan (hit6) (11114545 :: downCost.drop 12) 2 31456613 5797013 = false
  exact scan_reassemble (hit6) 11114545 (downCost.drop 12) 2 31456613 5797013
    (by decide) (by decide) down6Chunk65 down6Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk68 : scan (hit6) (downCost.drop 11) 1 20641587 16612039 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk69 : scan (hit6) (downCost.drop 10) 2 31456613 5797013 = false := by
  change scan (hit6) (10815026 :: downCost.drop 11) 2 31456613 5797013 = false
  exact scan_reassemble (hit6) 10815026 (downCost.drop 11) 2 31456613 5797013
    (by decide) (by decide) down6Chunk67 down6Chunk68

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk70 : scan (hit6) (downCost.drop 10) 1 21133040 16120586 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk71 : scan (hit6) (downCost.drop 9) 2 31456613 5797013 = false := by
  change scan (hit6) (10323573 :: downCost.drop 10) 2 31456613 5797013 = false
  exact scan_reassemble (hit6) 10323573 (downCost.drop 10) 2 31456613 5797013
    (by decide) (by decide) down6Chunk69 down6Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk72 : scan (hit6) (downCost.drop 9) 1 21678376 15575250 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk73 : scan (hit6) (downCost.drop 8) 2 31456613 5797013 = false := by
  change scan (hit6) (9778237 :: downCost.drop 9) 2 31456613 5797013 = false
  exact scan_reassemble (hit6) 9778237 (downCost.drop 9) 2 31456613 5797013
    (by decide) (by decide) down6Chunk71 down6Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk74 : scan (hit6) (downCost.drop 8) 1 21872782 15380844 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk75 : scan (hit6) (downCost.drop 7) 2 31456613 5797013 = false := by
  change scan (hit6) (9583831 :: downCost.drop 8) 2 31456613 5797013 = false
  exact scan_reassemble (hit6) 9583831 (downCost.drop 8) 2 31456613 5797013
    (by decide) (by decide) down6Chunk73 down6Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk76 : scan (hit6) (downCost.drop 7) 1 22946033 14307593 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk77 : scan (hit6) (downCost.drop 6) 2 31456613 5797013 = false := by
  change scan (hit6) (8510580 :: downCost.drop 7) 2 31456613 5797013 = false
  exact scan_reassemble (hit6) 8510580 (downCost.drop 7) 2 31456613 5797013
    (by decide) (by decide) down6Chunk75 down6Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk78 : scan (hit6) (downCost.drop 6) 1 23181969 14071657 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk79 : scan (hit6) (downCost.drop 5) 2 31456613 5797013 = false := by
  change scan (hit6) (8274644 :: downCost.drop 6) 2 31456613 5797013 = false
  exact scan_reassemble (hit6) 8274644 (downCost.drop 6) 2 31456613 5797013
    (by decide) (by decide) down6Chunk77 down6Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk80 : scan (hit6) (downCost.drop 5) 1 23676346 13577280 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk81 : scan (hit6) (downCost.drop 4) 2 31456613 5797013 = false := by
  change scan (hit6) (7780267 :: downCost.drop 5) 2 31456613 5797013 = false
  exact scan_reassemble (hit6) 7780267 (downCost.drop 5) 2 31456613 5797013
    (by decide) (by decide) down6Chunk79 down6Chunk80

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk82 : scan (hit6) (downCost.drop 4) 1 23935099 13318527 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk83 : scan (hit6) (downCost.drop 3) 2 31456613 5797013 = false := by
  change scan (hit6) (7521514 :: downCost.drop 4) 2 31456613 5797013 = false
  exact scan_reassemble (hit6) 7521514 (downCost.drop 4) 2 31456613 5797013
    (by decide) (by decide) down6Chunk81 down6Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk84 : scan (hit6) (downCost.drop 2) 3 37253626 0 = false := by
  change scan (hit6) (5797013 :: downCost.drop 3) 3 37253626 0 = false
  exact scan_reassemble (hit6) 5797013 (downCost.drop 3) 3 37253626 0
    (by decide) (by decide) down6Chunk64 down6Chunk83

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk85 : scan (hit6) (downCost.drop 12) 2 33501838 3751788 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk86 : scan (hit6) (downCost.drop 12) 1 22387293 14866333 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk87 : scan (hit6) (downCost.drop 11) 2 33501838 3751788 = false := by
  change scan (hit6) (11114545 :: downCost.drop 12) 2 33501838 3751788 = false
  exact scan_reassemble (hit6) 11114545 (downCost.drop 12) 2 33501838 3751788
    (by decide) (by decide) down6Chunk85 down6Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk88 : scan (hit6) (downCost.drop 11) 1 22686812 14566814 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk89 : scan (hit6) (downCost.drop 10) 2 33501838 3751788 = false := by
  change scan (hit6) (10815026 :: downCost.drop 11) 2 33501838 3751788 = false
  exact scan_reassemble (hit6) 10815026 (downCost.drop 11) 2 33501838 3751788
    (by decide) (by decide) down6Chunk87 down6Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk90 : scan (hit6) (downCost.drop 10) 1 23178265 14075361 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk91 : scan (hit6) (downCost.drop 9) 2 33501838 3751788 = false := by
  change scan (hit6) (10323573 :: downCost.drop 10) 2 33501838 3751788 = false
  exact scan_reassemble (hit6) 10323573 (downCost.drop 10) 2 33501838 3751788
    (by decide) (by decide) down6Chunk89 down6Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk92 : scan (hit6) (downCost.drop 9) 1 23723601 13530025 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk93 : scan (hit6) (downCost.drop 8) 2 33501838 3751788 = false := by
  change scan (hit6) (9778237 :: downCost.drop 9) 2 33501838 3751788 = false
  exact scan_reassemble (hit6) 9778237 (downCost.drop 9) 2 33501838 3751788
    (by decide) (by decide) down6Chunk91 down6Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk94 : scan (hit6) (downCost.drop 8) 1 23918007 13335619 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk95 : scan (hit6) (downCost.drop 7) 2 33501838 3751788 = false := by
  change scan (hit6) (9583831 :: downCost.drop 8) 2 33501838 3751788 = false
  exact scan_reassemble (hit6) 9583831 (downCost.drop 8) 2 33501838 3751788
    (by decide) (by decide) down6Chunk93 down6Chunk94

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk96 : scan (hit6) (downCost.drop 7) 1 24991258 12262368 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk97 : scan (hit6) (downCost.drop 6) 2 33501838 3751788 = false := by
  change scan (hit6) (8510580 :: downCost.drop 7) 2 33501838 3751788 = false
  exact scan_reassemble (hit6) 8510580 (downCost.drop 7) 2 33501838 3751788
    (by decide) (by decide) down6Chunk95 down6Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk98 : scan (hit6) (downCost.drop 6) 1 25227194 12026432 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk99 : scan (hit6) (downCost.drop 5) 2 33501838 3751788 = false := by
  change scan (hit6) (8274644 :: downCost.drop 6) 2 33501838 3751788 = false
  exact scan_reassemble (hit6) 8274644 (downCost.drop 6) 2 33501838 3751788
    (by decide) (by decide) down6Chunk97 down6Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk100 : scan (hit6) (downCost.drop 5) 1 25721571 11532055 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk101 : scan (hit6) (downCost.drop 4) 2 33501838 3751788 = false := by
  change scan (hit6) (7780267 :: downCost.drop 5) 2 33501838 3751788 = false
  exact scan_reassemble (hit6) 7780267 (downCost.drop 5) 2 33501838 3751788
    (by decide) (by decide) down6Chunk99 down6Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk102 : scan (hit6) (downCost.drop 4) 1 25980324 11273302 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk103 : scan (hit6) (downCost.drop 3) 2 33501838 3751788 = false := by
  change scan (hit6) (7521514 :: downCost.drop 4) 2 33501838 3751788 = false
  exact scan_reassemble (hit6) 7521514 (downCost.drop 4) 2 33501838 3751788
    (by decide) (by decide) down6Chunk101 down6Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk104 : scan (hit6) (downCost.drop 3) 1 27704825 9548801 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk105 : scan (hit6) (downCost.drop 2) 2 33501838 3751788 = false := by
  change scan (hit6) (5797013 :: downCost.drop 3) 2 33501838 3751788 = false
  exact scan_reassemble (hit6) 5797013 (downCost.drop 3) 2 33501838 3751788
    (by decide) (by decide) down6Chunk103 down6Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk106 : scan (hit6) (downCost.drop 1) 3 37253626 0 = false := by
  change scan (hit6) (3751788 :: downCost.drop 2) 3 37253626 0 = false
  exact scan_reassemble (hit6) 3751788 (downCost.drop 2) 3 37253626 0
    (by decide) (by decide) down6Chunk84 down6Chunk105

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk107 : scan (hit6) (downCost.drop 12) 2 34261273 2992353 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk108 : scan (hit6) (downCost.drop 12) 1 23146728 14106898 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk109 : scan (hit6) (downCost.drop 11) 2 34261273 2992353 = false := by
  change scan (hit6) (11114545 :: downCost.drop 12) 2 34261273 2992353 = false
  exact scan_reassemble (hit6) 11114545 (downCost.drop 12) 2 34261273 2992353
    (by decide) (by decide) down6Chunk107 down6Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk110 : scan (hit6) (downCost.drop 11) 1 23446247 13807379 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk111 : scan (hit6) (downCost.drop 10) 2 34261273 2992353 = false := by
  change scan (hit6) (10815026 :: downCost.drop 11) 2 34261273 2992353 = false
  exact scan_reassemble (hit6) 10815026 (downCost.drop 11) 2 34261273 2992353
    (by decide) (by decide) down6Chunk109 down6Chunk110

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk112 : scan (hit6) (downCost.drop 10) 1 23937700 13315926 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk113 : scan (hit6) (downCost.drop 9) 2 34261273 2992353 = false := by
  change scan (hit6) (10323573 :: downCost.drop 10) 2 34261273 2992353 = false
  exact scan_reassemble (hit6) 10323573 (downCost.drop 10) 2 34261273 2992353
    (by decide) (by decide) down6Chunk111 down6Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk114 : scan (hit6) (downCost.drop 9) 1 24483036 12770590 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk115 : scan (hit6) (downCost.drop 8) 2 34261273 2992353 = false := by
  change scan (hit6) (9778237 :: downCost.drop 9) 2 34261273 2992353 = false
  exact scan_reassemble (hit6) 9778237 (downCost.drop 9) 2 34261273 2992353
    (by decide) (by decide) down6Chunk113 down6Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk116 : scan (hit6) (downCost.drop 8) 1 24677442 12576184 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk117 : scan (hit6) (downCost.drop 7) 2 34261273 2992353 = false := by
  change scan (hit6) (9583831 :: downCost.drop 8) 2 34261273 2992353 = false
  exact scan_reassemble (hit6) 9583831 (downCost.drop 8) 2 34261273 2992353
    (by decide) (by decide) down6Chunk115 down6Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk118 : scan (hit6) (downCost.drop 7) 1 25750693 11502933 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk119 : scan (hit6) (downCost.drop 6) 2 34261273 2992353 = false := by
  change scan (hit6) (8510580 :: downCost.drop 7) 2 34261273 2992353 = false
  exact scan_reassemble (hit6) 8510580 (downCost.drop 7) 2 34261273 2992353
    (by decide) (by decide) down6Chunk117 down6Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk120 : scan (hit6) (downCost.drop 6) 1 25986629 11266997 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk121 : scan (hit6) (downCost.drop 5) 2 34261273 2992353 = false := by
  change scan (hit6) (8274644 :: downCost.drop 6) 2 34261273 2992353 = false
  exact scan_reassemble (hit6) 8274644 (downCost.drop 6) 2 34261273 2992353
    (by decide) (by decide) down6Chunk119 down6Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk122 : scan (hit6) (downCost.drop 5) 1 26481006 10772620 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk123 : scan (hit6) (downCost.drop 4) 2 34261273 2992353 = false := by
  change scan (hit6) (7780267 :: downCost.drop 5) 2 34261273 2992353 = false
  exact scan_reassemble (hit6) 7780267 (downCost.drop 5) 2 34261273 2992353
    (by decide) (by decide) down6Chunk121 down6Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk124 : scan (hit6) (downCost.drop 4) 1 26739759 10513867 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk125 : scan (hit6) (downCost.drop 3) 2 34261273 2992353 = false := by
  change scan (hit6) (7521514 :: downCost.drop 4) 2 34261273 2992353 = false
  exact scan_reassemble (hit6) 7521514 (downCost.drop 4) 2 34261273 2992353
    (by decide) (by decide) down6Chunk123 down6Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk126 : scan (hit6) (downCost.drop 3) 1 28464260 8789366 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk127 : scan (hit6) (downCost.drop 2) 2 34261273 2992353 = false := by
  change scan (hit6) (5797013 :: downCost.drop 3) 2 34261273 2992353 = false
  exact scan_reassemble (hit6) 5797013 (downCost.drop 3) 2 34261273 2992353
    (by decide) (by decide) down6Chunk125 down6Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk128 : scan (hit6) (downCost.drop 2) 1 30509485 6744141 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk129 : scan (hit6) (downCost.drop 1) 2 34261273 2992353 = false := by
  change scan (hit6) (3751788 :: downCost.drop 2) 2 34261273 2992353 = false
  exact scan_reassemble (hit6) 3751788 (downCost.drop 2) 2 34261273 2992353
    (by decide) (by decide) down6Chunk127 down6Chunk128

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6 : scan (hit6) (downCost.drop 0) 3 37253626 0 = false := by
  change scan (hit6) (2992353 :: downCost.drop 1) 3 37253626 0 = false
  exact scan_reassemble (hit6) 2992353 (downCost.drop 1) 3 37253626 0
    (by decide) (by decide) down6Chunk106 down6Chunk129

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row6 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=6) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 144494007 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 144494007 76389317 3 6 12541154 39135691 downCost upCost queries hit6 downOrder upOrder qBound
  · exact floor ([2992353,3751788,5797013] : List ℕ).toFinset downCost.toFinset 3 5797013 12541154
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=6 := by omega
  exact row6 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := SparseExchangePoints.answer
