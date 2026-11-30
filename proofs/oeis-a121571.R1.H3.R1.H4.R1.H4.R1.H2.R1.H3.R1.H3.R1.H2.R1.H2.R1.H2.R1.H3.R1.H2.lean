import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def queries : List ℕ := [300826816,301448189,305397408,305724604,308450574,309558226,313874798,317820142,319283240,319721795,320643716,322339319]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem downOrder : downCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem upOrder : upCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem qBound : ∀ q ∈ queries, q ≤ 239717577+82621742 := by decide +kernel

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
private def hit4 (q : ℕ) : Bool := (if q < 22997243 then (if q < 17022719 then (if q < 14714660 then (if q < 13636713 then (if q < 13197603 then (if q < 12994616 then (if q < 12864511 then (if q < 12821480 then (if q < 12806182 then (if q < 12797628 then (q == 12789858) else (if q < 12804683 then (q == 12797628) else (q == 12804683))) else (if q < 12809132 then (q == 12806182) else (if q < 12820832 then (q == 12809132) else (q == 12820832)))) else (if q < 12849546 then (if q < 12846520 then (q == 12821480) else (if q < 12849281 then (q == 12846520) else (q == 12849281))) else (if q < 12861901 then (if q < 12852231 then (q == 12849546) else (q == 12852231)) else (if q < 12864462 then (q == 12861901) else (q == 12864462))))) else (if q < 12944943 then (if q < 12875436 then (if q < 12867896 then (q == 12864511) else (if q < 12870060 then (q == 12867896) else (q == 12870060))) else (if q < 12914884 then (if q < 12882973 then (q == 12875436) else (q == 12882973)) else (if q < 12930374 then (q == 12914884) else (q == 12930374)))) else (if q < 12973544 then (if q < 12948613 then (q == 12944943) else (if q < 12960255 then (q == 12948613) else (q == 12960255))) else (if q < 12982582 then (if q < 12976154 then (q == 12973544) else (q == 12976154)) else (if q < 12983518 then (q == 12982582) else (q == 12983518)))))) else (if q < 13077073 then (if q < 13040207 then (if q < 13023932 then (if q < 12997763 then (q == 12994616) else (if q < 13000373 then (q == 12997763) else (q == 13000373))) else (if q < 13031702 then (q == 13023932) else (if q < 13037544 then (q == 13031702) else (q == 13037544)))) else (if q < 13062481 then (if q < 13042817 then (q == 13040207) else (if q < 13049941 then (q == 13042817) else (q == 13049941))) else (if q < 13070986 then (if q < 13069536 then (q == 13062481) else (q == 13069536)) else (if q < 13073985 then (q == 13070986) else (q == 13073985))))) else (if q < 13140099 then (if q < 13092220 then (if q < 13077662 then (q == 13077073) else (if q < 13091574 then (q == 13077662) else (q == 13091574))) else (if q < 13134913 then (if q < 13095161 then (q == 13092220) else (q == 13095161)) else (if q < 13139323 then (q == 13134913) else (q == 13139323)))) else (if q < 13182687 then (if q < 13166538 then (q == 13140099) else (if q < 13174075 then (q == 13166538) else (q == 13174075))) else (if q < 13189097 then (if q < 13188716 then (q == 13182687) else (q == 13188716)) else (if q < 13191707 then (q == 13189097) else (q == 13191707))))))) else (if q < 13408091 then (if q < 13306685 then (if q < 13285075 then (if q < 13261075 then (if q < 13197983 then (q == 13197603) else (if q < 13201184 then (q == 13197983) else (q == 13201184))) else (if q < 13265960 then (q == 13261075) else (if q < 13274303 then (q == 13265960) else (q == 13274303)))) else (if q < 13300740 then (if q < 13288911 then (q == 13285075) else (if q < 13296448 then (q == 13288911) else (q == 13296448))) else (if q < 13303350 then (if q < 13303017 then (q == 13300740) else (q == 13303017)) else (if q < 13305060 then (q == 13303350) else (q == 13305060))))) else (if q < 13367784 then (if q < 13340924 then (if q < 13338623 then (q == 13306685) else (if q < 13339978 then (q == 13338623) else (q == 13339978))) else (if q < 13348461 then (if q < 13342847 then (q == 13340924) else (q == 13342847)) else (if q < 13357438 then (q == 13348461) else (q == 13357438)))) else (if q < 13382965 then (if q < 13370685 then (q == 13367784) else (if q < 13380472 then (q == 13370685) else (q == 13380472))) else (if q < 13398414 then (if q < 13385946 then (q == 13382965) else (q == 13385946)) else (if q < 13404952 then (q == 13398414) else (q == 13404952)))))) else (if q < 13537393 then (if q < 13485173 then (if q < 13436318 then (if q < 13425750 then (q == 13408091) else (if q < 13426064 then (q == 13425750) else (q == 13426064))) else (if q < 13460104 then (if q < 13438928 then (q == 13436318) else (q == 13438928)) else (if q < 13466140 then (q == 13460104) else (q == 13466140)))) else (if q < 13513654 then (if q < 13513191 then (q == 13485173) else (if q < 13513646 then (q == 13513191) else (q == 13513646))) else (if q < 13519247 then (if q < 13516217 then (q == 13513654) else (q == 13516217)) else (if q < 13525179 then (q == 13519247) else (q == 13525179))))) else (if q < 13599146 then (if q < 13576922 then (if q < 13562926 then (q == 13537393) else (if q < 13569015 then (q == 13562926) else (q == 13569015))) else (if q < 13588610 then (if q < 13581555 then (q == 13576922) else (q == 13581555)) else (if q < 13596816 then (q == 13588610) else (q == 13596816)))) else (if q < 13630447 then (if q < 13612046 then (q == 13599146) else (if q < 13622971 then (q == 13612046) else (q == 13622971))) else (if q < 13633881 then (if q < 13630508 then (q == 13630447) else (q == 13630508)) else (if q < 13636158 then (q == 13633881) else (q == 13636158)))))))) else (if q < 14185820 then (if q < 13886858 then (if q < 13810016 then (if q < 13731053 then (if q < 13707147 then (if q < 13640215 then (q == 13636713) else (if q < 13696604 then (q == 13640215) else (q == 13696604))) else (if q < 13707790 then (q == 13707147) else (if q < 13730117 then (q == 13707790) else (q == 13730117)))) else (if q < 13747265 then (if q < 13732727 then (q == 13731053) else (if q < 13741232 then (q == 13732727) else (q == 13741232))) else (if q < 13771467 then (if q < 13747908 then (q == 13747265) else (q == 13747908)) else (if q < 13774152 then (q == 13771467) else (q == 13774152))))) else (if q < 13833868 then (if q < 13818521 then (if q < 13817071 then (q == 13810016) else (if q < 13818494 then (q == 13817071) else (q == 13818494))) else (if q < 13824608 then (if q < 13821520 then (q == 13818521) else (q == 13821520)) else (if q < 13831258 then (q == 13824608) else (q == 13831258)))) else (if q < 13864619 then (if q < 13847847 then (q == 13833868) else (if q < 13858908 then (q == 13847847) else (q == 13858908))) else (if q < 13874289 then (if q < 13870534 then (q == 13864619) else (q == 13870534)) else (if q < 13882448 then (q == 13874289) else (q == 13882448)))))) else (if q < 13995906 then (if q < 13939242 then (if q < 13924026 then (if q < 13890122 then (q == 13886858) else (if q < 13895361 then (q == 13890122) else (q == 13895361))) else (if q < 13929132 then (q == 13924026) else (if q < 13929957 then (q == 13929132) else (q == 13929957)))) else (if q < 13951746 then (if q < 13945138 then (q == 13939242) else (if q < 13945518 then (q == 13945138) else (q == 13945518))) else (if q < 13967411 then (if q < 13967125 then (q == 13951746) else (q == 13967125)) else (if q < 13978811 then (q == 13967411) else (q == 13978811))))) else (if q < 14095996 then (if q < 14052595 then (if q < 14013495 then (q == 13995906) else (if q < 14021838 then (q == 14013495) else (q == 14021838))) else (if q < 14087513 then (if q < 14069002 then (q == 14052595) else (q == 14069002)) else (if q < 14088459 then (q == 14087513) else (q == 14088459)))) else (if q < 14152487 then (if q < 14104608 then (q == 14095996) else (if q < 14118220 then (q == 14104608) else (q == 14118220))) else (if q < 14164399 then (if q < 14157593 then (q == 14152487) else (q == 14157593)) else (if q < 14183437 then (q == 14164399) else (q == 14183437))))))) else (if q < 14445680 then (if q < 14297463 then (if q < 14254099 then (if q < 14206996 then (if q < 14186463 then (q == 14185820) else (if q < 14201485 then (q == 14186463) else (q == 14201485))) else (if q < 14224938 then (q == 14206996) else (if q < 14251158 then (q == 14224938) else (q == 14251158)))) else (if q < 14263192 then (if q < 14257049 then (q == 14254099) else (if q < 14260726 then (q == 14257049) else (q == 14260726))) else (if q < 14272714 then (if q < 14269280 then (q == 14263192) else (q == 14269280)) else (if q < 14286691 then (q == 14272714) else (q == 14286691))))) else (if q < 14360849 then (if q < 14310461 then (if q < 14308836 then (q == 14297463) else (if q < 14309818 then (q == 14308836) else (q == 14309818))) else (if q < 14317977 then (if q < 14312379 then (q == 14310461) else (q == 14312379)) else (if q < 14358239 then (q == 14317977) else (q == 14358239)))) else (if q < 14383693 then (if q < 14362801 then (q == 14360849) else (if q < 14377982 then (q == 14362801) else (q == 14377982))) else (if q < 14392860 then (if q < 14384248 then (q == 14383693) else (q == 14384248)) else (if q < 14438138 then (q == 14392860) else (q == 14438138)))))) else (if q < 14581403 then (if q < 14488124 then (if q < 14469220 then (if q < 14454682 then (q == 14445680) else (if q < 14457292 then (q == 14454682) else (q == 14457292))) else (if q < 14480531 then (if q < 14479619 then (q == 14469220) else (q == 14479619)) else (if q < 14485461 then (q == 14480531) else (q == 14485461)))) else (if q < 14506066 then (if q < 14494800 then (q == 14488124) else (if q < 14497561 then (q == 14494800) else (q == 14497561))) else (if q < 14525579 then (if q < 14525435 then (q == 14506066) else (q == 14525435)) else (if q < 14558079 then (q == 14525579) else (q == 14558079))))) else (if q < 14642896 then (if q < 14621992 then (if q < 14597349 then (q == 14581403) else (if q < 14602421 then (q == 14597349) else (q == 14602421))) else (if q < 14637014 then (if q < 14625977 then (q == 14621992) else (q == 14625977)) else (if q < 14637657 then (q == 14637014) else (q == 14637657)))) else (if q < 14679121 then (if q < 14649101 then (q == 14642896) else (if q < 14676667 then (q == 14649101) else (q == 14676667))) else (if q < 14707835 then (if q < 14699281 then (q == 14679121) else (q == 14699281)) else (if q < 14708992 then (q == 14707835) else (q == 14708992))))))))) else (if q < 15841280 then (if q < 15272051 then (if q < 15016932 then (if q < 14873667 then (if q < 14786540 then (if q < 14744365 then (if q < 14719535 then (q == 14714660) else (if q < 14743441 then (q == 14719535) else (q == 14743441))) else (if q < 14744508 then (q == 14744365) else (if q < 14750934 then (q == 14744508) else (q == 14750934)))) else (if q < 14803232 then (if q < 14787823 then (q == 14786540) else (if q < 14790764 then (q == 14787823) else (q == 14790764))) else (if q < 14830882 then (if q < 14816537 then (q == 14803232) else (q == 14816537)) else (if q < 14846331 then (q == 14830882) else (q == 14846331))))) else (if q < 14941520 then (if q < 14911934 then (if q < 14884235 then (q == 14873667) else (if q < 14889991 then (q == 14884235) else (q == 14889991))) else (if q < 14933355 then (if q < 14933090 then (q == 14911934) else (q == 14933090)) else (if q < 14938910 then (q == 14933355) else (q == 14938910)))) else (if q < 14964134 then (if q < 14948271 then (q == 14941520) else (if q < 14961563 then (q == 14948271) else (q == 14961563))) else (if q < 14998693 then (if q < 14990923 then (q == 14964134) else (q == 14990923)) else (if q < 15001634 then (q == 14998693) else (q == 15001634)))))) else (if q < 15108384 then (if q < 15044653 then (if q < 15036527 then (if q < 15029472 then (q == 15016932) else (if q < 15034226 then (q == 15029472) else (q == 15034226))) else (if q < 15040976 then (q == 15036527) else (if q < 15044064 then (q == 15040976) else (q == 15044064)))) else (if q < 15059963 then (if q < 15057353 then (q == 15044653) else (if q < 15059914 then (q == 15057353) else (q == 15059914))) else (if q < 15101904 then (if q < 15078425 then (q == 15059963) else (q == 15078425)) else (if q < 15107741 then (q == 15101904) else (q == 15107741))))) else (if q < 15195825 then (if q < 15168175 then (if q < 15121353 then (q == 15108384) else (if q < 15155707 then (q == 15121353) else (q == 15155707))) else (if q < 15178970 then (if q < 15172433 then (q == 15168175) else (q == 15172433)) else (if q < 15193215 then (q == 15178970) else (q == 15193215)))) else (if q < 15228066 then (if q < 15218722 then (q == 15195825) else (if q < 15219384 then (q == 15218722) else (q == 15219384))) else (if q < 15263546 then (if q < 15232996 then (q == 15228066) else (q == 15232996)) else (if q < 15269437 then (q == 15263546) else (q == 15269437))))))) else (if q < 15500512 then (if q < 15371943 then (if q < 15295764 then (if q < 15273114 then (if q < 15272525 then (q == 15272051) else (if q < 15272970 then (q == 15272525) else (q == 15272970))) else (if q < 15275580 then (q == 15273114) else (if q < 15279175 then (q == 15275580) else (q == 15279175)))) else (if q < 15330365 then (if q < 15305614 then (q == 15295764) else (if q < 15322206 then (q == 15305614) else (q == 15322206))) else (if q < 15344884 then (if q < 15334775 then (q == 15330365) else (q == 15334775)) else (if q < 15349956 then (q == 15344884) else (q == 15349956))))) else (if q < 15426656 then (if q < 15386826 then (if q < 15372863 then (q == 15371943) else (if q < 15384549 then (q == 15372863) else (q == 15384549))) else (if q < 15393055 then (if q < 15387159 then (q == 15386826) else (q == 15387159)) else (if q < 15396636 then (q == 15393055) else (q == 15396636)))) else (if q < 15483208 then (if q < 15467070 then (q == 15426656) else (if q < 15469755 then (q == 15467070) else (q == 15469755))) else (if q < 15492043 then (if q < 15491900 then (q == 15483208) else (q == 15491900)) else (if q < 15498469 then (q == 15492043) else (q == 15498469)))))) else (if q < 15709098 then (if q < 15631770 then (if q < 15566137 then (if q < 15529211 then (q == 15500512) else (if q < 15543913 then (q == 15529211) else (q == 15543913))) else (if q < 15621202 then (if q < 15593866 then (q == 15566137) else (q == 15593866)) else (if q < 15629756 then (q == 15621202) else (q == 15629756)))) else (if q < 15672855 then (if q < 15634380 then (q == 15631770) else (if q < 15649402 then (q == 15634380) else (q == 15649402))) else (if q < 15689055 then (if q < 15680625 then (q == 15672855) else (q == 15680625)) else (if q < 15691509 then (q == 15689055) else (q == 15691509))))) else (if q < 15784062 then (if q < 15717197 then (if q < 15711669 then (q == 15709098) else (if q < 15714256 then (q == 15711669) else (q == 15714256))) else (if q < 15756753 then (if q < 15738458 then (q == 15717197) else (q == 15738458)) else (if q < 15777007 then (q == 15756753) else (q == 15777007)))) else (if q < 15800211 then (if q < 15788511 then (q == 15784062) else (if q < 15791599 then (q == 15788511) else (q == 15791599))) else (if q < 15825899 then (if q < 15806156 then (q == 15800211) else (q == 15806156)) else (if q < 15831610 then (q == 15825899) else (q == 15831610)))))))) else (if q < 16405129 then (if q < 16071744 then (if q < 15942717 then (if q < 15902599 then (if q < 15862352 then (if q < 15849439 then (q == 15841280) else (if q < 15855276 then (q == 15849439) else (q == 15855276))) else (if q < 15886055 then (q == 15862352) else (if q < 15902379 then (q == 15886055) else (q == 15902379)))) else (if q < 15917137 then (if q < 15910884 then (q == 15902599) else (if q < 15915067 then (q == 15910884) else (q == 15915067))) else (if q < 15920541 then (if q < 15917677 then (q == 15917137) else (q == 15917677)) else (if q < 15939641 then (q == 15920541) else (q == 15939641))))) else (if q < 16019586 then (if q < 15960659 then (if q < 15945478 then (q == 15942717) else (if q < 15953983 then (q == 15945478) else (q == 15953983))) else (if q < 15966257 then (if q < 15962897 then (q == 15960659) else (q == 15962897)) else (if q < 16011081 then (q == 15966257) else (q == 16011081)))) else (if q < 16043299 then (if q < 16026710 then (q == 16019586) else (if q < 16029320 then (q == 16026710) else (q == 16029320))) else (if q < 16056452 then (if q < 16053842 then (q == 16043299) else (q == 16053842)) else (if q < 16069741 then (q == 16056452) else (q == 16069741)))))) else (if q < 16253682 then (if q < 16155752 then (if q < 16124584 then (if q < 16090813 then (q == 16071744) else (if q < 16119478 then (q == 16090813) else (q == 16119478))) else (if q < 16133741 then (q == 16124584) else (if q < 16152811 then (q == 16133741) else (q == 16152811)))) else (if q < 16207606 then (if q < 16168476 then (q == 16155752) else (if q < 16191358 then (q == 16168476) else (q == 16191358))) else (if q < 16241545 then (if q < 16231199 then (q == 16207606) else (q == 16231199)) else (if q < 16251149 then (q == 16241545) else (q == 16251149))))) else (if q < 16359851 then (if q < 16278713 then (if q < 16264454 then (q == 16253682) else (if q < 16275827 then (q == 16264454) else (q == 16275827))) else (if q < 16337908 then (if q < 16308747 then (q == 16278713) else (q == 16308747)) else (if q < 16353089 then (q == 16337908) else (q == 16353089)))) else (if q < 16396188 then (if q < 16381272 then (q == 16359851) else (if q < 16386827 then (q == 16381272) else (q == 16386827))) else (if q < 16398940 then (if q < 16396937 then (q == 16396188) else (q == 16396937)) else (if q < 16399214 then (q == 16398940) else (q == 16399214))))))) else (if q < 16701518 then (if q < 16564340 then (if q < 16464732 then (if q < 16446610 then (if q < 16420390 then (q == 16405129) else (if q < 16439044 then (q == 16420390) else (q == 16439044))) else (if q < 16461791 then (q == 16446610) else (if q < 16464552 then (q == 16461791) else (q == 16464552)))) else (if q < 16504288 then (if q < 16482143 then (q == 16464732) else (if q < 16492570 then (q == 16482143) else (q == 16492570))) else (if q < 16553691 then (if q < 16523212 then (q == 16504288) else (q == 16523212)) else (if q < 16556301 then (q == 16553691) else (q == 16556301))))) else (if q < 16646161 then (if q < 16609887 then (if q < 16569270 then (q == 16564340) else (if q < 16609244 then (q == 16569270) else (q == 16609244))) else (if q < 16633590 then (if q < 16616092 then (q == 16609887) else (q == 16616092)) else (if q < 16635531 then (q == 16633590) else (q == 16635531)))) else (if q < 16675983 then (if q < 16664672 then (q == 16646161) else (if q < 16665212 then (q == 16664672) else (q == 16665212))) else (if q < 16693013 then (if q < 16686526 then (q == 16675983) else (q == 16686526)) else (if q < 16693381 then (q == 16693013) else (q == 16693381)))))) else (if q < 16835961 then (if q < 16797873 then (if q < 16726644 then (if q < 16710432 then (q == 16701518) else (if q < 16720887 then (q == 16710432) else (q == 16720887))) else (if q < 16791644 then (if q < 16753531 then (q == 16726644) else (q == 16753531)) else (if q < 16792801 then (q == 16791644) else (q == 16792801)))) else (if q < 16819279 then (if q < 16803344 then (q == 16797873) else (if q < 16803987 then (q == 16803344) else (q == 16803987))) else (if q < 16828317 then (if q < 16820780 then (q == 16819279) else (q == 16820780)) else (if q < 16834743 then (q == 16828317) else (q == 16834743))))) else (if q < 16927455 then (if q < 16874573 then (if q < 16850408 then (q == 16835961) else (if q < 16852572 then (q == 16850408) else (q == 16852572))) else (if q < 16903287 then (if q < 16900346 then (q == 16874573) else (q == 16900346)) else (if q < 16914987 then (q == 16903287) else (q == 16914987)))) else (if q < 16955141 then (if q < 16931125 then (q == 16927455) else (if q < 16939960 then (q == 16931125) else (q == 16939960))) else (if q < 16998684 then (if q < 16977128 then (q == 16955141) else (q == 16977128)) else (if q < 17001217 then (q == 16998684) else (q == 17001217)))))))))) else (if q < 19771023 then (if q < 18255226 then (if q < 17613020 then (if q < 17350296 then (if q < 17185713 then (if q < 17084132 then (if q < 17074086 then (if q < 17025329 then (q == 17022719) else (if q < 17026248 then (q == 17025329) else (q == 17026248))) else (if q < 17074732 then (q == 17074086) else (if q < 17077673 then (q == 17074732) else (q == 17077673)))) else (if q < 17136972 then (if q < 17085443 then (q == 17084132) else (if q < 17134362 then (q == 17085443) else (q == 17134362))) else (if q < 17146475 then (if q < 17143723 then (q == 17136972) else (q == 17143723)) else (if q < 17165199 then (q == 17146475) else (q == 17165199))))) else (if q < 17289197 then (if q < 17239516 then (if q < 17186375 then (q == 17185713) else (if q < 17236428 then (q == 17186375) else (q == 17236428))) else (if q < 17243587 then (if q < 17240105 then (q == 17239516) else (q == 17240105)) else (if q < 17274516 then (q == 17243587) else (q == 17274516)))) else (if q < 17311875 then (if q < 17297356 then (q == 17289197) else (if q < 17303193 then (q == 17297356) else (q == 17303193))) else (if q < 17321135 then (if q < 17316805 then (q == 17311875) else (q == 17316805)) else (if q < 17325359 then (q == 17321135) else (q == 17325359)))))) else (if q < 17434061 then (if q < 17365477 then (if q < 17359389 then (if q < 17356779 then (q == 17350296) else (if q < 17358801 then (q == 17356779) else (q == 17358801))) else (if q < 17362984 then (q == 17359389) else (if q < 17363627 then (q == 17362984) else (q == 17363627)))) else (if q < 17393696 then (if q < 17368458 then (q == 17365477) else (if q < 17387558 then (q == 17368458) else (q == 17387558))) else (if q < 17411328 then (if q < 17408576 then (q == 17393696) else (q == 17408576)) else (if q < 17414174 then (q == 17411328) else (q == 17414174))))) else (if q < 17568315 then (if q < 17474179 then (if q < 17458998 then (q == 17434061) else (if q < 17467503 then (q == 17458998) else (q == 17467503))) else (if q < 17550879 then (if q < 17501759 then (q == 17474179) else (q == 17501759)) else (if q < 17568082 then (q == 17550879) else (q == 17568082)))) else (if q < 17576728 then (if q < 17574118 then (q == 17568315) else (if q < 17575852 then (q == 17574118) else (q == 17575852))) else (if q < 17582278 then (if q < 17581658 then (q == 17576728) else (q == 17581658)) else (if q < 17605483 then (q == 17582278) else (q == 17605483))))))) else (if q < 17927650 then (if q < 17801033 then (if q < 17704643 then (if q < 17658500 then (if q < 17616393 then (q == 17613020) else (if q < 17621632 then (q == 17616393) else (q == 17621632))) else (if q < 17678660 then (q == 17658500) else (if q < 17679116 then (q == 17678660) else (q == 17679116)))) else (if q < 17724663 then (if q < 17713565 then (q == 17704643) else (if q < 17723744 then (q == 17713565) else (q == 17723744))) else (if q < 17772864 then (if q < 17756664 then (q == 17724663) else (q == 17756664)) else (if q < 17801006 then (q == 17772864) else (q == 17801006))))) else (if q < 17853046 then (if q < 17825208 then (if q < 17804032 then (q == 17801033) else (if q < 17822267 then (q == 17804032) else (q == 17822267))) else (if q < 17840705 then (if q < 17831667 then (q == 17825208) else (q == 17831667)) else (if q < 17847131 then (q == 17840705) else (q == 17847131)))) else (if q < 17886961 then (if q < 17864960 then (q == 17853046) else (if q < 17869370 then (q == 17864960) else (q == 17869370))) else (if q < 17912469 then (if q < 17909708 then (q == 17886961) else (q == 17909708)) else (if q < 17912734 then (q == 17912469) else (q == 17912734)))))) else (if q < 18115993 then (if q < 18057804 then (if q < 17996007 then (if q < 17928030 then (q == 17927650) else (if q < 17933248 then (q == 17928030) else (q == 17933248))) else (if q < 18035107 then (if q < 18004350 then (q == 17996007) else (q == 18004350)) else (if q < 18036732 then (q == 18035107) else (q == 18036732)))) else (if q < 18100732 then (if q < 18087120 then (q == 18057804) else (if q < 18097831 then (q == 18087120) else (q == 18097831))) else (if q < 18110519 then (if q < 18106336 then (q == 18100732) else (q == 18106336)) else (if q < 18113129 then (q == 18110519) else (q == 18113129))))) else (if q < 18196437 then (if q < 18156111 then (if q < 18135093 then (q == 18115993) else (if q < 18143198 then (q == 18135093) else (q == 18143198))) else (if q < 18158863 then (if q < 18158349 then (q == 18156111) else (q == 18158349)) else (if q < 18195491 then (q == 18158863) else (q == 18195491)))) else (if q < 18239561 then (if q < 18198101 then (q == 18196437) else (if q < 18208536 then (q == 18198101) else (q == 18208536))) else (if q < 18249294 then (if q < 18245704 then (q == 18239561) else (q == 18245704)) else (if q < 18251904 then (q == 18249294) else (q == 18251904)))))))) else (if q < 19031413 then (if q < 18600581 then (if q < 18403058 then (if q < 18324263 then (if q < 18291415 then (if q < 18267196 then (q == 18255226) else (if q < 18283878 then (q == 18267196) else (q == 18283878))) else (if q < 18300489 then (q == 18291415) else (if q < 18315617 then (q == 18300489) else (q == 18315617)))) else (if q < 18363928 then (if q < 18329193 then (q == 18324263) else (if q < 18348263 then (q == 18329193) else (q == 18348263))) else (if q < 18369167 then (if q < 18366205 then (q == 18363928) else (q == 18366205)) else (if q < 18375372 then (q == 18369167) else (q == 18375372))))) else (if q < 18471279 then (if q < 18426651 then (if q < 18406035 then (q == 18403058) else (if q < 18418439 then (q == 18406035) else (q == 18418439))) else (if q < 18470636 then (if q < 18449134 then (q == 18426651) else (q == 18449134)) else (if q < 18470779 then (q == 18470636) else (q == 18470779)))) else (if q < 18548541 then (if q < 18474165 then (q == 18471279) else (if q < 18504199 then (q == 18474165) else (q == 18504199))) else (if q < 18594392 then (if q < 18588240 then (q == 18548541) else (q == 18588240)) else (if q < 18594666 then (q == 18594392) else (q == 18594666)))))) else (if q < 18813394 then (if q < 18729970 then (if q < 18691504 then (if q < 18625408 then (q == 18600581) else (if q < 18660004 then (q == 18625408) else (q == 18660004))) else (if q < 18722433 then (q == 18691504) else (if q < 18725953 then (q == 18722433) else (q == 18725953)))) else (if q < 18769052 then (if q < 18745635 then (q == 18729970) else (if q < 18759792 then (q == 18745635) else (q == 18759792))) else (if q < 18773276 then (if q < 18770335 then (q == 18769052) else (q == 18770335)) else (if q < 18804696 then (q == 18773276) else (q == 18804696))))) else (if q < 18945636 then (if q < 18841613 then (if q < 18822638 then (q == 18813394) else (if q < 18834655 then (q == 18822638) else (q == 18834655))) else (if q < 18894446 then (if q < 18881978 then (q == 18841613) else (q == 18881978)) else (if q < 18922096 then (q == 18894446) else (q == 18922096)))) else (if q < 18998796 then (if q < 18987096 then (q == 18945636) else (if q < 18993239 then (q == 18987096) else (q == 18993239))) else (if q < 19022035 then (if q < 19016738 then (q == 18998796) else (q == 19016738)) else (if q < 19023769 then (q == 19022035) else (q == 19023769))))))) else (if q < 19360651 then (if q < 19220781 then (if q < 19122907 then (if q < 19051123 then (if q < 19038950 then (q == 19031413) else (if q < 19048024 then (q == 19038950) else (q == 19048024))) else (if q < 19060937 then (q == 19051123) else (if q < 19065119 then (q == 19060937) else (q == 19065119)))) else (if q < 19167941 then (if q < 19124910 then (q == 19122907) else (if q < 19161482 then (q == 19124910) else (q == 19161482))) else (if q < 19218171 then (if q < 19210578 then (q == 19167941) else (q == 19210578)) else (if q < 19218314 then (q == 19218171) else (q == 19218314))))) else (if q < 19279584 then (if q < 19255482 then (if q < 19220924 then (q == 19220781) else (if q < 19251949 then (q == 19220924) else (q == 19251949))) else (if q < 19263685 then (if q < 19258092 then (q == 19255482) else (q == 19258092)) else (if q < 19270184 then (q == 19263685) else (q == 19270184)))) else (if q < 19312877 then (if q < 19288126 then (q == 19279584) else (if q < 19303803 then (q == 19288126) else (q == 19303803))) else (if q < 19327396 then (if q < 19317287 then (q == 19312877) else (q == 19317287)) else (if q < 19332468 then (q == 19327396) else (q == 19332468)))))) else (if q < 19520811 then (if q < 19469968 then (if q < 19381165 then (if q < 19375567 then (q == 19360651) else (if q < 19378319 then (q == 19375567) else (q == 19378319))) else (if q < 19439039 then (if q < 19409168 then (q == 19381165) else (q == 19409168)) else (if q < 19452267 then (q == 19439039) else (q == 19452267)))) else (if q < 19483024 then (if q < 19474555 then (q == 19469968) else (if q < 19477505 then (q == 19474555) else (q == 19477505))) else (if q < 19516587 then (if q < 19495137 then (q == 19483024) else (q == 19495137)) else (if q < 19517870 then (q == 19516587) else (q == 19517870))))) else (if q < 19644354 then (if q < 19576378 then (if q < 19548649 then (q == 19520811) else (if q < 19560929 then (q == 19548649) else (q == 19560929))) else (if q < 19606780 then (if q < 19588623 then (q == 19576378) else (q == 19588623)) else (if q < 19643408 then (q == 19606780) else (q == 19643408)))) else (if q < 19691610 then (if q < 19651891 then (q == 19644354) else (if q < 19671634 then (q == 19651891) else (q == 19671634))) else (if q < 19763534 then (if q < 19742358 then (q == 19691610) else (q == 19742358)) else (if q < 19769570 then (q == 19763534) else (q == 19769570))))))))) else (if q < 21341901 then (if q < 20489893 then (if q < 20073325 then (if q < 19892040 then (if q < 19814122 then (if q < 19798658 then (if q < 19772180 then (q == 19771023) else (if q < 19782723 then (q == 19772180) else (q == 19782723))) else (if q < 19807696 then (q == 19798658) else (if q < 19808472 then (q == 19807696) else (q == 19808472)))) else (if q < 19853952 then (if q < 19817084 then (q == 19814122) else (if q < 19831951 then (q == 19817084) else (q == 19831951))) else (if q < 19872445 then (if q < 19866356 then (q == 19853952) else (q == 19866356)) else (if q < 19884985 then (q == 19872445) else (q == 19884985))))) else (if q < 20005627 then (if q < 19933877 then (if q < 19909017 then (q == 19892040) else (if q < 19915476 then (q == 19909017) else (q == 19915476))) else (if q < 19999484 then (if q < 19948769 then (q == 19933877) else (q == 19948769)) else (if q < 20002098 then (q == 19999484) else (q == 20002098)))) else (if q < 20036157 then (if q < 20011220 then (q == 20005627) else (if q < 20025811 then (q == 20011220) else (q == 20025811))) else (if q < 20060412 then (if q < 20051338 then (q == 20036157) else (q == 20051338)) else (if q < 20064822 then (q == 20060412) else (q == 20064822)))))) else (if q < 20270555 then (if q < 20193552 then (if q < 20125854 then (if q < 20110189 then (q == 20073325) else (if q < 20123102 then (q == 20110189) else (q == 20123102))) else (if q < 20137298 then (q == 20125854) else (if q < 20173870 then (q == 20137298) else (q == 20173870)))) else (if q < 20227456 then (if q < 20199802 then (q == 20193552) else (if q < 20224057 then (q == 20199802) else (q == 20224057))) else (if q < 20232562 then (if q < 20230559 then (q == 20227456) else (q == 20230559)) else (if q < 20242672 then (q == 20232562) else (q == 20242672))))) else (if q < 20391889 then (if q < 20336158 then (if q < 20282572 then (q == 20270555) else (if q < 20296184 then (q == 20282572) else (q == 20296184))) else (if q < 20372432 then (if q < 20342363 then (q == 20336158) else (q == 20342363)) else (if q < 20390943 then (q == 20372432) else (q == 20390943)))) else (if q < 20421556 then (if q < 20393553 then (q == 20391889) else (if q < 20399426 then (q == 20393553) else (q == 20399426))) else (if q < 20464655 then (if q < 20441156 then (q == 20421556) else (q == 20441156)) else (if q < 20486867 then (q == 20464655) else (q == 20486867))))))) else (if q < 20937653 then (if q < 20684030 then (if q < 20613891 then (if q < 20555231 then (if q < 20530258 then (q == 20489893) else (if q < 20554588 then (q == 20530258) else (q == 20554588))) else (if q < 20561657 then (q == 20555231) else (if q < 20592399 then (q == 20561657) else (q == 20592399)))) else (if q < 20664279 then (if q < 20647184 then (q == 20613891) else (if q < 20658495 then (q == 20647184) else (q == 20658495))) else (if q < 20681412 then (if q < 20666231 then (q == 20664279) else (q == 20666231)) else (if q < 20684022 then (q == 20681412) else (q == 20684022))))) else (if q < 20801791 then (if q < 20736043 then (if q < 20692944 then (q == 20684030) else (if q < 20703399 then (q == 20692944) else (q == 20703399))) else (if q < 20775313 then (if q < 20760722 then (q == 20736043) else (q == 20760722)) else (if q < 20780385 then (q == 20775313) else (q == 20780385)))) else (if q < 20884833 then (if q < 20820860 then (q == 20801791) else (if q < 20857085 then (q == 20820860) else (q == 20857085))) else (if q < 20922472 then (if q < 20921405 then (q == 20884833) else (q == 20921405)) else (if q < 20925422 then (q == 20922472) else (q == 20925422)))))) else (if q < 21212190 then (if q < 21018090 then (if q < 20971592 then (if q < 20941087 then (q == 20937653) else (if q < 20965787 then (q == 20941087) else (q == 20965787))) else (if q < 20981196 then (if q < 20980097 then (q == 20971592) else (q == 20980097)) else (if q < 20983729 then (q == 20981196) else (q == 20983729)))) else (if q < 21119967 then (if q < 21032110 then (q == 21018090) else (if q < 21089898 then (q == 21032110) else (q == 21089898))) else (if q < 21128987 then (if q < 21122577 then (q == 21119967) else (q == 21122577)) else (if q < 21134932 then (q == 21128987) else (q == 21134932))))) else (if q < 21294387 then (if q < 21246575 then (if q < 21218940 then (q == 21212190) else (if q < 21244950 then (q == 21218940) else (q == 21244950))) else (if q < 21279868 then (if q < 21270794 then (q == 21246575) else (q == 21270794)) else (if q < 21294353 then (q == 21279868) else (q == 21294353)))) else (if q < 21320362 then (if q < 21302123 then (q == 21294387) else (if q < 21304733 then (q == 21302123) else (q == 21304733))) else (if q < 21339291 then (if q < 21332902 then (q == 21320362) else (q == 21332902)) else (if q < 21339957 then (q == 21339291) else (q == 21339957)))))))) else (if q < 22129329 then (if q < 21709349 then (if q < 21471605 then (if q < 21406030 then (if q < 21363393 then (if q < 21347494 then (q == 21341901) else (if q < 21348083 then (q == 21347494) else (q == 21348083))) else (if q < 21376208 then (q == 21363393) else (if q < 21396686 then (q == 21376208) else (q == 21396686)))) else (if q < 21450934 then (if q < 21411814 then (q == 21406030) else (if q < 21450015 then (q == 21411814) else (q == 21450015))) else (if q < 21459137 then (if q < 21453544 then (q == 21450934) else (q == 21453544)) else (if q < 21462128 then (q == 21459137) else (q == 21462128))))) else (if q < 21566976 then (if q < 21522848 then (if q < 21483578 then (q == 21471605) else (if q < 21499255 then (q == 21483578) else (q == 21499255))) else (if q < 21550827 then (if q < 21527920 then (q == 21522848) else (q == 21527920)) else (if q < 21558364 then (q == 21550827) else (q == 21558364)))) else (if q < 21670007 then (if q < 21573771 then (q == 21566976) else (if q < 21604620 then (q == 21573771) else (q == 21604620))) else (if q < 21687155 then (if q < 21675373 then (q == 21670007) else (q == 21675373)) else (if q < 21690589 then (q == 21687155) else (q == 21690589)))))) else (if q < 22017686 then (if q < 21882467 then (if q < 21814179 then (if q < 21784075 then (q == 21709349) else (if q < 21786638 then (q == 21784075) else (q == 21786638))) else (if q < 21847343 then (q == 21814179) else (if q < 21869473 then (q == 21847343) else (q == 21869473)))) else (if q < 21966475 then (if q < 21915760 then (q == 21882467) else (if q < 21937810 then (q == 21915760) else (q == 21937810))) else (if q < 21992485 then (if q < 21978175 then (q == 21966475) else (q == 21978175)) else (if q < 22003148 then (q == 21992485) else (q == 22003148))))) else (if q < 22087492 then (if q < 22040316 then (if q < 22018329 then (q == 22017686) else (if q < 22027403 then (q == 22018329) else (q == 22027403))) else (if q < 22044498 then (if q < 22041888 then (q == 22040316) else (q == 22041888)) else (if q < 22080437 then (q == 22044498) else (q == 22080437)))) else (if q < 22095029 then (if q < 22088848 then (q == 22087492) else (if q < 22089436 then (q == 22088848) else (q == 22089436))) else (if q < 22117605 then (if q < 22104289 then (q == 22095029) else (q == 22104289)) else (if q < 22125710 then (q == 22117605) else (q == 22125710))))))) else (if q < 22474516 then (if q < 22314511 then (if q < 22191048 then (if q < 22144221 then (if q < 22140861 then (q == 22129329) else (if q < 22141375 then (q == 22140861) else (q == 22141375))) else (if q < 22144710 then (q == 22144221) else (if q < 22147320 then (q == 22144710) else (q == 22147320)))) else (if q < 22221107 then (if q < 22197550 then (q == 22191048) else (if q < 22209663 then (q == 22197550) else (q == 22209663))) else (if q < 22298129 then (if q < 22249708 then (q == 22221107) else (q == 22249708)) else (if q < 22306775 then (q == 22298129) else (q == 22306775))))) else (if q < 22422908 then (if q < 22359882 then (if q < 22332750 then (q == 22314511) else (if q < 22351679 then (q == 22332750) else (q == 22351679))) else (if q < 22388547 then (if q < 22385570 then (q == 22359882) else (q == 22385570)) else (if q < 22419509 then (q == 22388547) else (q == 22419509)))) else (if q < 22434690 then (if q < 22428014 then (q == 22422908) else (if q < 22431646 then (q == 22428014) else (q == 22431646))) else (if q < 22456884 then (if q < 22456241 then (q == 22434690) else (q == 22456241)) else (if q < 22471906 then (q == 22456884) else (q == 22471906)))))) else (if q < 22787208 then (if q < 22708559 then (if q < 22576904 then (if q < 22567884 then (q == 22474516) else (if q < 22570752 then (q == 22567884) else (q == 22570752))) else (if q < 22617008 then (if q < 22579257 then (q == 22576904) else (q == 22579257)) else (if q < 22631270 then (q == 22617008) else (q == 22631270)))) else (if q < 22750040 then (if q < 22727713 then (q == 22708559) else (if q < 22742304 then (q == 22727713) else (q == 22742304))) else (if q < 22767831 then (if q < 22765221 then (q == 22750040) else (q == 22765221)) else (if q < 22767982 then (q == 22767831) else (q == 22767982))))) else (if q < 22888396 then (if q < 22824125 then (if q < 22787851 then (q == 22787208) else (if q < 22796000 then (q == 22787851) else (q == 22796000))) else (if q < 22859731 then (if q < 22851824 then (q == 22824125) else (q == 22851824)) else (if q < 22873245 then (q == 22859731) else (q == 22873245)))) else (if q < 22928148 then (if q < 22894855 then (q == 22888396) else (if q < 22919522 then (q == 22894855) else (q == 22919522))) else (if q < 22968642 then (if q < 22938583 then (q == 22928148) else (q == 22938583)) else (if q < 22989956 then (q == 22968642) else (q == 22989956))))))))))) else (if q < 31378450 then (if q < 26439396 then (if q < 24663924 then (if q < 23882607 then (if q < 23468629 then (if q < 23211941 then (if q < 23107417 then (if q < 23021462 then (if q < 23006281 then (q == 22997243) else (if q < 23013925 then (q == 23006281) else (q == 23013925))) else (if q < 23030074 then (q == 23021462) else (if q < 23047631 then (q == 23030074) else (q == 23047631)))) else (if q < 23200826 then (if q < 23133105 then (q == 23107417) else (if q < 23179181 then (q == 23133105) else (q == 23179181))) else (if q < 23203776 then (if q < 23203436 then (q == 23200826) else (q == 23203436)) else (if q < 23206386 then (q == 23203776) else (q == 23206386))))) else (if q < 23363677 then (if q < 23262096 then (if q < 23222051 then (q == 23211941) else (if q < 23234555 then (q == 23222051) else (q == 23234555))) else (if q < 23328759 then (if q < 23324439 then (q == 23262096) else (q == 23324439)) else (if q < 23330384 then (q == 23328759) else (q == 23330384)))) else (if q < 23440402 then (if q < 23378162 then (q == 23363677) else (if q < 23378805 then (q == 23378162) else (q == 23378805))) else (if q < 23460017 then (if q < 23452480 then (q == 23440402) else (q == 23452480)) else (if q < 23466246 then (q == 23460017) else (q == 23466246)))))) else (if q < 23667057 then (if q < 23542946 then (if q < 23533967 then (if q < 23489805 then (q == 23468629) else (if q < 23489839 then (q == 23489805) else (q == 23489839))) else (if q < 23534743 then (q == 23533967) else (if q < 23537353 then (q == 23534743) else (q == 23537353)))) else (if q < 23589292 then (if q < 23543535 then (q == 23542946) else (if q < 23571660 then (q == 23543535) else (q == 23571660))) else (if q < 23654146 then (if q < 23592627 then (q == 23589292) else (q == 23592627)) else (if q < 23657580 then (q == 23654146) else (q == 23657580))))) else (if q < 23762428 then (if q < 23746046 then (if q < 23737491 then (q == 23667057) else (if q < 23740101 then (q == 23737491) else (q == 23740101))) else (if q < 23753816 then (if q < 23752082 then (q == 23746046) else (q == 23752082)) else (if q < 23754692 then (q == 23753816) else (q == 23754692)))) else (if q < 23795166 then (if q < 23777609 then (q == 23762428) else (if q < 23781170 then (q == 23777609) else (q == 23781170))) else (if q < 23836464 then (if q < 23799596 then (q == 23795166) else (q == 23799596)) else (if q < 23854957 then (q == 23836464) else (q == 23854957))))))) else (if q < 24299741 then (if q < 24092701 then (if q < 23982090 then (if q < 23919823 then (if q < 23897988 then (q == 23882607) else (if q < 23904801 then (q == 23897988) else (q == 23904801))) else (if q < 23950971 then (q == 23919823) else (if q < 23959476 then (q == 23950971) else (q == 23959476)))) else (if q < 24018669 then (if q < 23993732 then (q == 23982090) else (if q < 24009631 then (q == 23993732) else (q == 24009631))) else (if q < 24033850 then (if q < 24027174 then (q == 24018669) else (q == 24027174)) else (if q < 24076294 then (q == 24033850) else (q == 24076294))))) else (if q < 24188098 then (if q < 24125697 then (if q < 24108366 then (q == 24092701) else (if q < 24111212 then (q == 24108366) else (q == 24111212))) else (if q < 24156476 then (if q < 24128307 then (q == 24125697) else (q == 24128307)) else (if q < 24172800 then (q == 24156476) else (q == 24172800)))) else (if q < 24216164 then (if q < 24213138 then (q == 24188098) else (if q < 24215899 then (q == 24213138) else (q == 24215899))) else (if q < 24231080 then (if q < 24225184 then (q == 24216164) else (q == 24225184)) else (if q < 24281502 then (q == 24231080) else (q == 24281502)))))) else (if q < 24404162 then (if q < 24373455 then (if q < 24326873 then (if q < 24318670 then (q == 24299741) else (if q < 24321162 then (q == 24318670) else (q == 24321162))) else (if q < 24340162 then (if q < 24336827 then (q == 24326873) else (q == 24336827)) else (if q < 24342772 then (q == 24340162) else (q == 24342772)))) else (if q < 24381938 then (if q < 24374401 then (q == 24373455) else (if q < 24376065 then (q == 24374401) else (q == 24376065))) else (if q < 24390550 then (if q < 24386500 then (q == 24381938) else (q == 24386500)) else (if q < 24401681 then (q == 24390550) else (q == 24401681))))) else (if q < 24547131 then (if q < 24472405 then (if q < 24416559 then (q == 24404162) else (if q < 24469379 then (q == 24416559) else (q == 24469379))) else (if q < 24502227 then (if q < 24493581 then (q == 24472405) else (q == 24493581)) else (if q < 24537743 then (q == 24502227) else (q == 24537743)))) else (if q < 24583999 then (if q < 24549134 then (q == 24547131) else (if q < 24555334 then (q == 24549134) else (q == 24555334))) else (if q < 24648743 then (if q < 24596403 then (q == 24583999) else (q == 24596403)) else (if q < 24651693 then (q == 24648743) else (q == 24651693)))))))) else (if q < 25620717 then (if q < 25197876 then (if q < 24923599 then (if q < 24766204 then (if q < 24669635 then (if q < 24666534 then (q == 24663924) else (if q < 24667358 then (q == 24666534) else (q == 24667358))) else (if q < 24669968 then (q == 24669635) else (if q < 24743234 then (q == 24669968) else (q == 24743234)))) else (if q < 24840236 then (if q < 24774709 then (q == 24766204) else (if q < 24826722 then (q == 24774709) else (q == 24826722))) else (if q < 24904011 then (if q < 24867345 then (q == 24840236) else (q == 24867345)) else (if q < 24907934 then (q == 24904011) else (q == 24907934))))) else (if q < 25073765 then (if q < 24963434 then (if q < 24935633 then (q == 24923599) else (if q < 24962609 then (q == 24935633) else (q == 24962609))) else (if q < 25000602 then (if q < 24997065 then (q == 24963434) else (q == 24997065)) else (if q < 25014622 then (q == 25000602) else (q == 25014622)))) else (if q < 25105089 then (if q < 25074408 then (q == 25073765) else (if q < 25102479 then (q == 25074408) else (q == 25102479))) else (if q < 25138085 then (if q < 25123600 then (q == 25105089) else (q == 25123600)) else (if q < 25185408 then (q == 25138085) else (q == 25185408)))))) else (if q < 25396278 then (if q < 25284635 then (if q < 25225526 then (if q < 25200486 then (q == 25197876) else (if q < 25216914 then (q == 25200486) else (q == 25216914))) else (if q < 25229087 then (q == 25225526) else (if q < 25243083 then (q == 25229087) else (q == 25243083)))) else (if q < 25296669 then (if q < 25287245 then (q == 25284635) else (if q < 25295750 then (q == 25287245) else (q == 25295750))) else (if q < 25345905 then (if q < 25302874 then (q == 25296669) else (q == 25302874)) else (if q < 25394326 then (q == 25345905) else (q == 25394326))))) else (if q < 25490769 then (if q < 25414069 then (if q < 25398888 then (q == 25396278) else (if q < 25407393 then (q == 25398888) else (q == 25407393))) else (if q < 25441649 then (if q < 25435620 then (q == 25414069) else (q == 25435620)) else (if q < 25481767 then (q == 25441649) else (q == 25481767)))) else (if q < 25556283 then (if q < 25514008 then (q == 25490769) else (if q < 25524211 then (q == 25514008) else (q == 25524211))) else (if q < 25573614 then (if q < 25561522 then (q == 25556283) else (q == 25561522)) else (if q < 25591556 then (q == 25573614) else (q == 25591556))))))) else (if q < 26050409 then (if q < 25849598 then (if q < 25729419 then (if q < 25664081 then (if q < 25635898 then (q == 25620717) else (if q < 25655469 then (q == 25635898) else (q == 25655469))) else (if q < 25673101 then (q == 25664081) else (if q < 25678997 then (q == 25673101) else (q == 25678997)))) else (if q < 25766587 then (if q < 25744600 then (q == 25729419) else (if q < 25762157 then (q == 25744600) else (q == 25762157))) else (if q < 25823910 then (if q < 25821300 then (q == 25766587) else (q == 25821300)) else (if q < 25829855 then (q == 25823910) else (q == 25829855))))) else (if q < 25976622 then (if q < 25864979 then (if q < 25852079 then (q == 25849598) else (if q < 25852624 then (q == 25852079) else (q == 25852624))) else (if q < 25948021 then (if q < 25920322 then (q == 25864979) else (q == 25920322)) else (if q < 25974997 then (q == 25948021) else (q == 25974997)))) else (if q < 26024400 then (if q < 25985660 then (q == 25976622) else (if q < 26000841 then (q == 25985660) else (q == 26000841))) else (if q < 26034780 then (if q < 26027010 then (q == 26024400) else (q == 26027010)) else (if q < 26043285 then (q == 26034780) else (q == 26043285)))))) else (if q < 26288153 then (if q < 26111841 then (if q < 26074453 then (if q < 26062949 then (q == 26050409) else (if q < 26070004 then (q == 26062949) else (q == 26070004))) else (if q < 26086153 then (if q < 26077541 then (q == 26074453) else (q == 26077541)) else (if q < 26093440 then (q == 26086153) else (q == 26093440)))) else (if q < 26183155 then (if q < 26117552 then (q == 26111841) else (if q < 26135381 then (q == 26117552) else (q == 26135381))) else (if q < 26192175 then (if q < 26189184 then (q == 26183155) else (q == 26189184)) else (if q < 26229302 then (q == 26192175) else (q == 26229302))))) else (if q < 26357541 then (if q < 26305528 then (if q < 26297023 then (q == 26288153) else (if q < 26303818 then (q == 26297023) else (q == 26303818))) else (if q < 26309057 then (if q < 26308138 then (q == 26305528) else (q == 26308138)) else (if q < 26315262 then (q == 26309057) else (q == 26315262)))) else (if q < 26405420 then (if q < 26368252 then (q == 26357541) else (if q < 26383550 then (q == 26368252) else (q == 26383550))) else (if q < 26420636 then (if q < 26410526 then (q == 26405420) else (q == 26410526)) else (if q < 26426532 then (q == 26420636) else (q == 26426532))))))))) else (if q < 28500980 then (if q < 27491202 then (if q < 26996374 then (if q < 26747733 then (if q < 26599614 then (if q < 26550396 then (if q < 26514122 then (q == 26439396) else (if q < 26522325 then (q == 26514122) else (q == 26522325))) else (if q < 26577390 then (q == 26550396) else (if q < 26586002 then (q == 26577390) else (q == 26586002)))) else (if q < 26710225 then (if q < 26645793 then (q == 26599614) else (if q < 26667857 then (q == 26645793) else (q == 26667857))) else (if q < 26733195 then (if q < 26732552 then (q == 26710225) else (q == 26732552)) else (if q < 26744586 then (q == 26733195) else (q == 26744586))))) else (if q < 26861986 then (if q < 26833688 then (if q < 26750343 then (q == 26747733) else (if q < 26774545 then (q == 26750343) else (q == 26774545))) else (if q < 26842243 then (if q < 26834336 then (q == 26833688) else (q == 26834336)) else (if q < 26859376 then (q == 26842243) else (q == 26859376)))) else (if q < 26895829 then (if q < 26865087 then (q == 26861986) else (if q < 26877367 then (q == 26865087) else (q == 26877367))) else (if q < 26951154 then (if q < 26938686 then (q == 26895829) else (q == 26938686)) else (if q < 26961925 then (q == 26951154) else (q == 26961925)))))) else (if q < 27269217 then (if q < 27105076 then (if q < 27062797 then (if q < 27039473 then (q == 26996374) else (if q < 27055673 then (q == 27039473) else (q == 27055673))) else (if q < 27083815 then (q == 27062797) else (if q < 27089929 then (q == 27083815) else (q == 27089929)))) else (if q < 27188898 then (if q < 27158061 then (q == 27105076) else (if q < 27186288 then (q == 27158061) else (q == 27186288))) else (if q < 27204563 then (if q < 27192517 then (q == 27188898) else (q == 27192517)) else (if q < 27210074 then (q == 27204563) else (q == 27210074))))) else (if q < 27395938 then (if q < 27300541 then (if q < 27287159 then (q == 27269217) else (if q < 27297931 then (q == 27287159) else (q == 27297931))) else (if q < 27361317 then (if q < 27312896 then (q == 27300541) else (q == 27312896)) else (if q < 27393328 then (q == 27361317) else (q == 27393328)))) else (if q < 27457760 then (if q < 27422914 then (q == 27395938) else (if q < 27448758 then (q == 27422914) else (q == 27448758))) else (if q < 27480087 then (if q < 27472317 then (q == 27457760) else (q == 27472317)) else (if q < 27482697 then (q == 27480087) else (q == 27482697))))))) else (if q < 28058806 then (if q < 27709460 then (if q < 27583298 then (if q < 27525458 then (if q < 27497878 then (q == 27491202) else (if q < 27522370 then (q == 27497878) else (q == 27522370))) else (if q < 27526047 then (q == 27525458) else (if q < 27528513 then (q == 27526047) else (q == 27528513)))) else (if q < 27631072 then (if q < 27589778 then (q == 27583298) else (if q < 27597817 then (q == 27589778) else (q == 27597817))) else (if q < 27645331 then (if q < 27640092 then (q == 27631072) else (q == 27640092)) else (if q < 27649569 then (q == 27645331) else (q == 27649569))))) else (if q < 27787008 then (if q < 27744940 then (if q < 27720003 then (q == 27709460) else (if q < 27722613 then (q == 27720003) else (q == 27722613))) else (if q < 27756974 then (if q < 27753445 then (q == 27744940) else (q == 27753445)) else (if q < 27760121 then (q == 27756974) else (q == 27760121)))) else (if q < 27936433 then (if q < 27831350 then (q == 27787008) else (if q < 27887313 then (q == 27831350) else (q == 27887313))) else (if q < 27964602 then (if q < 27941988 then (q == 27936433) else (q == 27941988)) else (if q < 28053144 then (q == 27964602) else (q == 28053144)))))) else (if q < 28276048 then (if q < 28198676 then (if q < 28110819 then (if q < 28060431 then (q == 28058806) else (if q < 28108209 then (q == 28060431) else (q == 28108209))) else (if q < 28195650 then (if q < 28170449 then (q == 28110819) else (q == 28170449)) else (if q < 28196293 then (q == 28195650) else (q == 28196293)))) else (if q < 28222462 then (if q < 28219190 then (q == 28198676) else (if q < 28219852 then (q == 28219190) else (q == 28219852))) else (if q < 28269905 then (if q < 28264014 then (q == 28222462) else (q == 28264014)) else (if q < 28272993 then (q == 28269905) else (q == 28272993))))) else (if q < 28387627 then (if q < 28322674 then (if q < 28281605 then (q == 28276048) else (if q < 28282253 then (q == 28281605) else (q == 28282253))) else (if q < 28330833 then (if q < 28325284 then (q == 28322674) else (q == 28325284)) else (if q < 28343746 then (q == 28330833) else (q == 28343746)))) else (if q < 28444291 then (if q < 28392866 then (q == 28387627) else (if q < 28399071 then (q == 28392866) else (q == 28399071))) else (if q < 28492475 then (if q < 28470148 then (q == 28444291) else (q == 28470148)) else (if q < 28494478 then (q == 28492475) else (q == 28494478)))))))) else (if q < 29915455 then (if q < 29146606 then (if q < 28809234 then (if q < 28634848 then (if q < 28552993 then (if q < 28503590 then (q == 28500980) else (if q < 28537846 then (q == 28503590) else (q == 28537846))) else (if q < 28610205 then (q == 28552993) else (if q < 28634205 then (q == 28610205) else (q == 28634205)))) else (if q < 28691977 then (if q < 28649870 then (q == 28634848) else (if q < 28652480 then (q == 28649870) else (q == 28652480))) else (if q < 28757221 then (if q < 28735076 then (q == 28691977) else (q == 28735076)) else (if q < 28800679 then (q == 28757221) else (q == 28800679))))) else (if q < 28945946 then (if q < 28905677 then (if q < 28858354 then (q == 28809234) else (if q < 28886523 then (q == 28858354) else (q == 28886523))) else (if q < 28943185 then (if q < 28918145 then (q == 28905677) else (q == 28918145)) else (if q < 28945795 then (q == 28943185) else (q == 28945795)))) else (if q < 29056920 then (if q < 29029788 then (q == 28945946) else (if q < 29045734 then (q == 29029788) else (q == 29045734))) else (if q < 29091281 then (if q < 29072819 then (q == 29056920) else (q == 29072819)) else (if q < 29120597 then (q == 29091281) else (q == 29120597)))))) else (if q < 29506723 then (if q < 29279181 then (if q < 29208038 then (if q < 29167920 then (q == 29146606) else (if q < 29191826 then (q == 29167920) else (q == 29191826))) else (if q < 29231578 then (q == 29208038) else (if q < 29242013 then (q == 29231578) else (q == 29242013)))) else (if q < 29384350 then (if q < 29285381 then (q == 29279181) else (if q < 29381740 then (q == 29285381) else (q == 29381740))) else (if q < 29400015 then (if q < 29389905 then (q == 29384350) else (q == 29389905)) else (if q < 29482611 then (q == 29400015) else (q == 29482611))))) else (if q < 29711931 then (if q < 29556769 then (if q < 29506866 then (q == 29506723) else (if q < 29556126 then (q == 29506866) else (q == 29556126))) else (if q < 29646593 then (if q < 29612322 then (q == 29556769) else (q == 29612322)) else (if q < 29667107 then (q == 29646593) else (q == 29667107)))) else (if q < 29793269 then (if q < 29723965 then (q == 29711931) else (if q < 29727112 then (q == 29723965) else (q == 29727112))) else (if q < 29806422 then (if q < 29803812 then (q == 29793269) else (q == 29803812)) else (if q < 29840783 then (q == 29806422) else (q == 29840783))))))) else (if q < 30553957 then (if q < 30254401 then (if q < 30058122 then (if q < 29955573 then (if q < 29918065 then (q == 29915455) else (if q < 29930533 then (q == 29918065) else (q == 29930533))) else (if q < 29957576 then (q == 29955573) else (if q < 30025797 then (q == 29957576) else (q == 30025797)))) else (if q < 30139894 then (if q < 30084600 then (q == 30058122) else (if q < 30137440 then (q == 30084600) else (q == 30137440))) else (if q < 30248596 then (if q < 30165667 then (q == 30139894) else (q == 30165667)) else (if q < 30254258 then (q == 30248596) else (q == 30254258))))) else (if q < 30394128 then (if q < 30306271 then (if q < 30291569 then (q == 30254401) else (if q < 30303661 then (q == 30291569) else (q == 30303661))) else (if q < 30359857 then (if q < 30350764 then (q == 30306271) else (q == 30350764)) else (if q < 30366062 then (q == 30359857) else (q == 30366062)))) else (if q < 30411796 then (if q < 30396131 then (q == 30394128) else (if q < 30409044 then (q == 30396131) else (q == 30409044))) else (if q < 30459466 then (if q < 30414642 then (q == 30411796) else (q == 30414642)) else (if q < 30504837 then (q == 30459466) else (q == 30504837)))))) else (if q < 30887429 then (if q < 30689930 then (if q < 30582126 then (if q < 30568514 then (q == 30553957) else (if q < 30577196 then (q == 30568514) else (q == 30577196))) else (if q < 30624710 then (if q < 30622100 then (q == 30582126) else (q == 30622100)) else (if q < 30679495 then (q == 30624710) else (q == 30679495)))) else (if q < 30805657 then (if q < 30705111 then (q == 30689930) else (if q < 30727098 then (q == 30705111) else (q == 30727098))) else (if q < 30841173 then (if q < 30816200 then (q == 30805657) else (q == 30816200)) else (if q < 30847599 then (q == 30841173) else (q == 30847599))))) else (if q < 31198569 then (if q < 31087588 then (if q < 30969964 then (q == 30887429) else (if q < 31038185 then (q == 30969964) else (q == 31038185))) else (if q < 31143666 then (if q < 31113597 then (q == 31087588) else (q == 31113597)) else (if q < 31175029 then (q == 31143666) else (q == 31175029)))) else (if q < 31316049 then (if q < 31251729 then (q == 31198569) else (if q < 31252372 then (q == 31251729) else (q == 31252372))) else (if q < 31372245 then (if q < 31318052 then (q == 31316049) else (q == 31318052)) else (if q < 31375840 then (q == 31372245) else (q == 31375840)))))))))) else (if q < 38222375 then (if q < 34687623 then (if q < 33011652 then (if q < 32221249 then (if q < 31769520 then (if q < 31532517 then (if q < 31473714 then (if q < 31408519 then (q == 31378450) else (if q < 31427030 then (q == 31408519) else (q == 31427030))) else (if q < 31473857 then (q == 31473714) else (if q < 31474633 then (q == 31473857) else (q == 31474633)))) else (if q < 31691972 then (if q < 31590675 then (q == 31532517) else (if q < 31613584 then (q == 31590675) else (q == 31613584))) else (if q < 31717499 then (if q < 31702318 then (q == 31691972) else (q == 31702318)) else (if q < 31739486 then (q == 31717499) else (q == 31739486))))) else (if q < 32025113 then (if q < 31859713 then (if q < 31807774 then (q == 31769520) else (if q < 31813862 then (q == 31807774) else (q == 31813862))) else (if q < 31999264 then (if q < 31922564 then (q == 31859713) else (q == 31922564)) else (if q < 32001874 then (q == 31999264) else (q == 32001874)))) else (if q < 32125985 then (if q < 32065587 then (q == 32025113) else (if q < 32070017 then (q == 32065587) else (q == 32070017))) else (if q < 32156054 then (if q < 32153028 then (q == 32125985) else (q == 32153028)) else (if q < 32168409 then (q == 32156054) else (q == 32168409)))))) else (if q < 32483492 then (if q < 32289090 then (if q < 32258560 then (if q < 32221392 then (q == 32221249) else (if q < 32252417 then (q == 32221392) else (q == 32252417))) else (if q < 32264117 then (q == 32258560) else (if q < 32280052 then (q == 32264117) else (q == 32280052)))) else (if q < 32330440 then (if q < 32304271 then (q == 32289090) else (if q < 32313345 then (q == 32304271) else (q == 32313345))) else (if q < 32361119 then (if q < 32338210 then (q == 32330440) else (q == 32338210)) else (if q < 32375378 then (q == 32361119) else (q == 32375378))))) else (if q < 32646486 then (if q < 32495605 then (if q < 32486102 then (q == 32483492) else (if q < 32487021 then (q == 32486102) else (q == 32487021))) else (if q < 32591583 then (if q < 32535505 then (q == 32495605) else (q == 32535505)) else (if q < 32607248 then (q == 32591583) else (q == 32607248)))) else (if q < 32783191 then (if q < 32742826 then (q == 32646486) else (if q < 32772648 then (q == 32742826) else (q == 32772648))) else (if q < 32820162 then (if q < 32817552 then (q == 32783191) else (q == 32817552)) else (if q < 32936955 then (q == 32820162) else (q == 32936955))))))) else (if q < 33761190 then (if q < 33375510 then (if q < 33137766 then (if q < 33053773 then (if q < 33013655 then (q == 33011652) else (if q < 33036625 then (q == 33013655) else (q == 33036625))) else (if q < 33073793 then (q == 33053773) else (if q < 33077975 then (q == 33073793) else (q == 33077975)))) else (if q < 33180797 then (if q < 33165416 then (q == 33137766) else (if q < 33174338 then (q == 33165416) else (q == 33174338))) else (if q < 33233637 then (if q < 33224525 then (q == 33180797) else (q == 33224525)) else (if q < 33283040 then (q == 33233637) else (q == 33283040))))) else (if q < 33603971 then (if q < 33492328 then (if q < 33394021 then (q == 33375510) else (if q < 33465123 then (q == 33394021) else (q == 33465123))) else (if q < 33513504 then (if q < 33507993 then (q == 33492328) else (q == 33507993)) else (if q < 33557666 then (q == 33513504) else (q == 33557666)))) else (if q < 33669309 then (if q < 33616326 then (q == 33603971) else (if q < 33664747 then (q == 33616326) else (q == 33664747))) else (if q < 33706477 then (if q < 33684490 then (q == 33669309) else (q == 33684490)) else (if q < 33752188 then (q == 33706477) else (q == 33752188)))))) else (if q < 34305201 then (if q < 34123045 then (if q < 33801308 then (if q < 33775781 then (q == 33761190) else (if q < 33786127 then (q == 33775781) else (q == 33786127))) else (if q < 33943522 then (if q < 33823295 then (q == 33801308) else (q == 33823295)) else (if q < 34026043 then (q == 33943522) else (q == 34026043)))) else (if q < 34236913 then (if q < 34190743 then (q == 34123045) else (if q < 34231108 then (q == 34190743) else (q == 34231108))) else (if q < 34245418 then (if q < 34239863 then (q == 34236913) else (q == 34239863)) else (if q < 34297431 then (q == 34245418) else (q == 34297431))))) else (if q < 34525892 then (if q < 34397154 then (if q < 34342369 then (q == 34305201) else (if q < 34363861 then (q == 34342369) else (q == 34363861))) else (if q < 34454012 then (if q < 34414249 then (q == 34397154) else (q == 34414249)) else (if q < 34499723 then (q == 34454012) else (q == 34499723)))) else (if q < 34570830 then (if q < 34567444 then (q == 34525892) else (if q < 34570054 then (q == 34567444) else (q == 34570054))) else (if q < 34628714 then (if q < 34585683 then (q == 34570830) else (q == 34585683)) else (if q < 34672442 then (q == 34628714) else (q == 34672442)))))))) else (if q < 36440870 then (if q < 35570962 then (if q < 35147788 then (if q < 34955910 then (if q < 34788169 then (if q < 34691057 then (q == 34687623) else (if q < 34773578 then (q == 34691057) else (q == 34773578))) else (if q < 34869941 then (q == 34788169) else (if q < 34938278 then (q == 34869941) else (q == 34938278)))) else (if q < 35044966 then (if q < 34978643 then (q == 34955910) else (if q < 35020764 then (q == 34978643) else (q == 35020764))) else (if q < 35126178 then (if q < 35112664 then (q == 35044966) else (q == 35112664)) else (if q < 35132407 then (q == 35126178) else (q == 35132407))))) else (if q < 35354757 then (if q < 35221575 then (if q < 35161784 then (q == 35147788) else (if q < 35209107 then (q == 35161784) else (q == 35209107))) else (if q < 35317589 then (if q < 35249225 then (q == 35221575) else (q == 35249225)) else (if q < 35333218 then (q == 35317589) else (q == 35333218)))) else (if q < 35409542 then (if q < 35360350 then (q == 35354757) else (if q < 35376249 then (q == 35360350) else (q == 35376249))) else (if q < 35459319 then (if q < 35419977 then (q == 35409542) else (q == 35419977)) else (if q < 35474984 then (q == 35459319) else (q == 35474984)))))) else (if q < 36033152 then (if q < 35753118 then (if q < 35693335 then (if q < 35684830 then (q == 35570962) else (if q < 35687780 then (q == 35684830) else (q == 35687780))) else (if q < 35700011 then (q == 35693335) else (if q < 35703445 then (q == 35700011) else (q == 35703445)))) else (if q < 35860199 then (if q < 35768299 then (q == 35753118) else (if q < 35790286 then (q == 35768299) else (q == 35790286))) else (if q < 36015361 then (if q < 35993034 then (q == 35860199) else (q == 35993034)) else (if q < 36030542 then (q == 36015361) else (q == 36030542))))) else (if q < 36221495 then (if q < 36135540 then (if q < 36048099 then (q == 36033152) else (if q < 36109852 then (q == 36048099) else (q == 36109852))) else (if q < 36203904 then (if q < 36138566 then (q == 36135540) else (q == 36138566)) else (if q < 36206854 then (q == 36203904) else (q == 36206854)))) else (if q < 36320722 then (if q < 36233963 then (q == 36221495) else (if q < 36262564 then (q == 36233963) else (q == 36262564))) else (if q < 36381240 then (if q < 36329227 then (q == 36320722) else (q == 36329227)) else (if q < 36432365 then (q == 36381240) else (q == 36432365))))))) else (if q < 37321630 then (if q < 36765506 then (if q < 36589760 then (if q < 36492883 then (if q < 36469097 then (q == 36440870) else (if q < 36471707 then (q == 36469097) else (q == 36471707))) else (if q < 36537821 then (q == 36492883) else (if q < 36574095 then (q == 36537821) else (q == 36574095)))) else (if q < 36669492 then (if q < 36595705 then (q == 36589760) else (if q < 36609701 then (q == 36595705) else (q == 36609701))) else (if q < 36755160 then (if q < 36740569 then (q == 36669492) else (q == 36740569)) else (if q < 36762896 then (q == 36755160) else (q == 36762896))))) else (if q < 36922901 then (if q < 36802674 then (if q < 36780687 then (q == 36765506) else (if q < 36800064 then (q == 36780687) else (q == 36800064))) else (if q < 36857387 then (if q < 36808267 then (q == 36802674) else (q == 36808267)) else (if q < 36883075 then (q == 36857387) else (q == 36883075)))) else (if q < 37128775 then (if q < 37019137 then (q == 36922901) else (if q < 37060487 then (q == 37019137) else (q == 37060487))) else (if q < 37216216 then (if q < 37147928 then (q == 37128775) else (q == 37147928)) else (if q < 37219242 then (q == 37216216) else (q == 37219242)))))) else (if q < 37667002 then (if q < 37478459 then (if q < 37376533 then (if q < 37341615 then (q == 37321630) else (if q < 37343240 then (q == 37341615) else (q == 37343240))) else (if q < 37393628 then (if q < 37391018 then (q == 37376533) else (q == 37391018)) else (if q < 37417027 then (q == 37393628) else (q == 37417027)))) else (if q < 37555802 then (if q < 37496016 then (q == 37478459) else (if q < 37550209 then (q == 37496016) else (q == 37550209))) else (if q < 37651821 then (if q < 37586483 then (q == 37555802) else (q == 37586483)) else (if q < 37654771 then (q == 37651821) else (q == 37654771))))) else (if q < 37895463 then (if q < 37743702 then (if q < 37670436 then (q == 37667002) else (if q < 37681880 then (q == 37670436) else (q == 37681880))) else (if q < 37777144 then (if q < 37768639 then (q == 37743702) else (q == 37768639)) else (if q < 37783820 then (q == 37777144) else (q == 37783820)))) else (if q < 38105557 then (if q < 37917014 then (q == 37895463) else (if q < 38076843 then (q == 37917014) else (q == 38076843))) else (if q < 38188486 then (if q < 38141163 then (q == 38105557) else (q == 38141163)) else (if q < 38200954 then (q == 38188486) else (q == 38200954))))))))) else (if q < 43519579 then (if q < 40301009 then (if q < 39114919 then (if q < 38524679 then (if q < 38334018 then (if q < 38243551 then (if q < 38225994 then (q == 38222375) else (if q < 38228604 then (q == 38225994) else (q == 38228604))) else (if q < 38287713 then (q == 38243551) else (if q < 38305304 then (q == 38287713) else (q == 38305304)))) else (if q < 38429415 then (if q < 38346373 then (q == 38334018) else (if q < 38399356 then (q == 38346373) else (q == 38399356))) else (if q < 38508404 then (if q < 38482235 then (q == 38429415) else (q == 38482235)) else (if q < 38516174 then (q == 38508404) else (q == 38516174))))) else (if q < 38789532 then (if q < 38664549 then (if q < 38561990 then (q == 38524679) else (if q < 38576692 then (q == 38561990) else (q == 38576692))) else (if q < 38673569 then (if q < 38667159 then (q == 38664549) else (q == 38667159)) else (if q < 38756090 then (q == 38673569) else (q == 38756090)))) else (if q < 38920790 then (if q < 38824378 then (q == 38789532) else (if q < 38838935 then (q == 38824378) else (q == 38838935))) else (if q < 39086621 then (if q < 39027478 then (q == 38920790) else (q == 39027478)) else (if q < 39089231 then (q == 39086621) else (q == 39089231)))))) else (if q < 39648871 then (if q < 39308606 then (if q < 39231737 then (if q < 39144296 then (q == 39114919) else (if q < 39191619 then (q == 39144296) else (q == 39191619))) else (if q < 39255939 then (q == 39231737) else (if q < 39300101 then (q == 39255939) else (q == 39300101)))) else (if q < 39537067 then (if q < 39315730 then (q == 39308606) else (if q < 39358761 then (q == 39315730) else (q == 39358761))) else (if q < 39586470 then (if q < 39553474 then (q == 39537067) else (q == 39553474)) else (if q < 39589080 then (q == 39586470) else (q == 39589080))))) else (if q < 39862454 then (if q < 39735630 then (if q < 39670292 then (q == 39648871) else (if q < 39685957 then (q == 39670292) else (q == 39685957))) else (if q < 39836766 then (if q < 39750811 then (q == 39735630) else (q == 39750811)) else (if q < 39842711 then (q == 39836766) else (q == 39842711)))) else (if q < 40009907 then (if q < 39939154 then (q == 39862454) else (if q < 39979272 then (q == 39939154) else (q == 39979272))) else (if q < 40204007 then (if q < 40189366 then (q == 40009907) else (q == 40189366)) else (if q < 40272295 then (q == 40204007) else (q == 40272295))))))) else (if q < 41504058 then (if q < 40757442 then (if q < 40534538 then (if q < 40423382 then (if q < 40396406 then (q == 40301009) else (if q < 40417827 then (q == 40396406) else (q == 40417827))) else (if q < 40475395 then (q == 40423382) else (if q < 40483165 then (q == 40475395) else (q == 40483165)))) else (if q < 40723081 then (if q < 40592213 then (q == 40534538) else (if q < 40645799 then (q == 40592213) else (q == 40645799))) else (if q < 40748018 then (if q < 40745408 then (q == 40723081) else (q == 40745408)) else (if q < 40756523 then (q == 40748018) else (q == 40756523))))) else (if q < 41222930 then (if q < 40951542 then (if q < 40763199 then (q == 40757442) else (if q < 40839899 then (q == 40763199) else (q == 40839899))) else (if q < 41198728 then (if q < 41111287 then (q == 40951542) else (q == 41111287)) else (if q < 41201754 then (q == 41198728) else (q == 41201754)))) else (if q < 41325752 then (if q < 41282073 then (q == 41222930) else (if q < 41284683 then (q == 41282073) else (q == 41284683))) else (if q < 41399539 then (if q < 41339748 then (q == 41325752) else (q == 41339748)) else (if q < 41495553 then (q == 41399539) else (q == 41495553)))))) else (if q < 42507191 then (if q < 42123675 then (if q < 41652948 then (if q < 41538314 then (q == 41504058) else (if q < 41637283 then (q == 41538314) else (q == 41637283))) else (if q < 41946263 then (if q < 41658187 then (q == 41652948) else (q == 41658187)) else (if q < 42093716 then (q == 41946263) else (q == 42093716)))) else (if q < 42211116 then (if q < 42170998 then (q == 42123675) else (if q < 42208506 then (q == 42170998) else (q == 42208506))) else (if q < 42384818 then (if q < 42287816 then (q == 42211116) else (q == 42287816)) else (if q < 42411927 then (q == 42384818) else (q == 42411927))))) else (if q < 42918533 then (if q < 42647061 then (if q < 42507334 then (q == 42507191) else (if q < 42559204 then (q == 42507334) else (q == 42559204))) else (if q < 42806890 then (if q < 42649671 then (q == 42647061) else (q == 42649671)) else (if q < 42841251 then (q == 42806890) else (q == 42841251)))) else (if q < 43058590 then (if q < 42958651 then (q == 42918533) else (if q < 43035351 then (q == 42958651) else (q == 43035351))) else (if q < 43306739 then (if q < 43106104 then (q == 43058590) else (q == 43106104)) else (if q < 43397206 then (q == 43306739) else (q == 43397206)))))))) else (if q < 48953101 then (if q < 46039060 then (if q < 44591143 then (if q < 43853639 then (if q < 43625178 then (if q < 43568982 then (q == 43519579) else (if q < 43571592 then (q == 43568982) else (q == 43571592))) else (if q < 43679963 then (q == 43625178) else (if q < 43819278 then (q == 43679963) else (q == 43819278)))) else (if q < 44254807 then (if q < 43955251 then (q == 43853639) else (if q < 43970432 then (q == 43955251) else (q == 43970432))) else (if q < 44378918 then (if q < 44319127 then (q == 44254807) else (q == 44319127)) else (if q < 44408987 then (q == 44378918) else (q == 44408987))))) else (if q < 45330908 then (if q < 45002342 then (if q < 44702786 then (q == 44591143) else (if q < 44739954 then (q == 44702786) else (q == 44739954))) else (if q < 45264585 then (if q < 45073095 then (q == 45002342) else (q == 45073095)) else (if q < 45267195 then (q == 45264585) else (q == 45267195)))) else (if q < 45603531 then (if q < 45418349 then (q == 45330908) else (if q < 45486570 then (q == 45418349) else (q == 45486570))) else (if q < 45856904 then (if q < 45820630 then (q == 45603531) else (q == 45820630)) else (if q < 46014730 then (q == 45856904) else (q == 46014730)))))) else (if q < 47526360 then (if q < 46823763 then (if q < 46492796 then (if q < 46054241 then (q == 46039060) else (if q < 46165884 then (q == 46054241) else (q == 46165884))) else (if q < 46778825 then (if q < 46604439 then (q == 46492796) else (q == 46604439)) else (if q < 46786595 then (q == 46778825) else (q == 46786595)))) else (if q < 47066629 then (if q < 47026511 then (q == 46823763) else (if q < 47051448 then (q == 47026511) else (q == 47051448))) else (if q < 47502158 then (if q < 47414717 then (q == 47066629) else (q == 47414717)) else (if q < 47505184 then (q == 47502158) else (q == 47505184))))) else (if q < 48249693 then (if q < 47798983 then (if q < 47570522 then (q == 47526360) else (if q < 47629182 then (q == 47570522) else (q == 47629182))) else (if q < 47940713 then (if q < 47836151 then (q == 47798983) else (q == 47836151)) else (if q < 47956378 then (q == 47940713) else (q == 47956378)))) else (if q < 48514546 then (if q < 48427105 then (q == 48249693) else (if q < 48474428 then (q == 48427105) else (q == 48474428))) else (if q < 48688248 then (if q < 48685298 then (q == 48514546) else (q == 48685298)) else (if q < 48862634 then (q == 48688248) else (q == 48862634))))))) else (if q < 51781495 then (if q < 50148396 then (if q < 49472175 then (if q < 49110320 then (if q < 49018439 then (q == 48953101) else (if q < 49033620 then (q == 49018439) else (q == 49033620))) else (if q < 49221963 then (q == 49110320) else (if q < 49262081 then (q == 49221963) else (q == 49262081)))) else (if q < 49765974 then (if q < 49610169 then (q == 49472175) else (if q < 49700636 then (q == 49610169) else (q == 49700636))) else (if q < 49875022 then (if q < 49803142 then (q == 49765974) else (q == 49803142)) else (if q < 50122708 then (q == 49875022) else (q == 50122708))))) else (if q < 50769107 then (if q < 50558237 then (if q < 50394096 then (q == 50148396) else (if q < 50481537 then (q == 50394096) else (q == 50481537))) else (if q < 50622557 then (if q < 50586951 then (q == 50558237) else (q == 50586951)) else (if q < 50682348 then (q == 50622557) else (q == 50682348)))) else (if q < 51305772 then (if q < 50920092 then (q == 50769107) else (if q < 51229072 then (q == 50920092) else (q == 51229072))) else (if q < 51570625 then (if q < 51508872 then (q == 51305772) else (q == 51508872)) else (if q < 51667627 then (q == 51570625) else (q == 51667627)))))) else (if q < 54285151 then (if q < 52670760 then (if q < 52089699 then (if q < 51790000 then (q == 51781495) else (if q < 51842013 then (q == 51790000) else (q == 51842013))) else (if q < 52318160 then (if q < 52232205 then (q == 52089699) else (q == 52232205)) else (if q < 52589548 then (q == 52318160) else (q == 52589548)))) else (if q < 53537616 then (if q < 53204475 then (q == 52670760) else (if q < 53244593 then (q == 53204475) else (q == 53244593))) else (if q < 53683148 then (if q < 53592681 then (q == 53537616) else (q == 53592681)) else (if q < 53748486 then (q == 53683148) else (q == 53748486))))) else (if q < 56572060 then (if q < 55288284 then (if q < 54605069 then (q == 54285151) else (if q < 55211584 then (q == 54605069) else (q == 55211584))) else (if q < 56106572 then (if q < 55650139 then (q == 55288284) else (q == 55650139)) else (if q < 56300672 then (q == 56106572) else (q == 56300672)))) else (if q < 61515014 then (if q < 58267663 then (q == 56572060) else (if q < 60051916 then (q == 58267663) else (q == 60051916))) else (if q < 62875490 then (if q < 61953569 then (q == 61515014) else (q == 61953569)) else (if q < 64571093 then (q == 62875490) else (q == 64571093))))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 239717577 12769977 hit4) (upCost.drop 0) 4 69851765 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan (hit4) (downCost.drop 20) 3 64571093 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan (hit4) (downCost.drop 20) 2 44629396 19941697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan (hit4) (downCost.drop 19) 3 64571093 0 = false := by
  change scan (hit4) (19941697 :: downCost.drop 20) 3 64571093 0 = false
  exact scan_reassemble (hit4) 19941697 (downCost.drop 20) 3 64571093 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan (hit4) (downCost.drop 19) 2 45039140 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan (hit4) (downCost.drop 18) 3 64571093 0 = false := by
  change scan (hit4) (19531953 :: downCost.drop 19) 3 64571093 0 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 19) 3 64571093 0
    (by decide) (by decide) down4Chunk2 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan (hit4) (downCost.drop 19) 2 45338659 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan (hit4) (downCost.drop 19) 1 25806706 38764387 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan (hit4) (downCost.drop 18) 2 45338659 19232434 = false := by
  change scan (hit4) (19531953 :: downCost.drop 19) 2 45338659 19232434 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 19) 2 45338659 19232434
    (by decide) (by decide) down4Chunk5 down4Chunk6

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan (hit4) (downCost.drop 17) 3 64571093 0 = false := by
  change scan (hit4) (19232434 :: downCost.drop 18) 3 64571093 0 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 18) 3 64571093 0
    (by decide) (by decide) down4Chunk4 down4Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan (hit4) (downCost.drop 19) 2 45830112 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan (hit4) (downCost.drop 19) 1 26298159 38272934 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan (hit4) (downCost.drop 18) 2 45830112 18740981 = false := by
  change scan (hit4) (19531953 :: downCost.drop 19) 2 45830112 18740981 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 19) 2 45830112 18740981
    (by decide) (by decide) down4Chunk9 down4Chunk10

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan (hit4) (downCost.drop 18) 1 26597678 37973415 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan (hit4) (downCost.drop 17) 2 45830112 18740981 = false := by
  change scan (hit4) (19232434 :: downCost.drop 18) 2 45830112 18740981 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 18) 2 45830112 18740981
    (by decide) (by decide) down4Chunk11 down4Chunk12

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan (hit4) (downCost.drop 16) 3 64571093 0 = false := by
  change scan (hit4) (18740981 :: downCost.drop 17) 3 64571093 0 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 17) 3 64571093 0
    (by decide) (by decide) down4Chunk8 down4Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan (hit4) (downCost.drop 19) 2 46375448 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan (hit4) (downCost.drop 19) 1 26843495 37727598 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan (hit4) (downCost.drop 18) 2 46375448 18195645 = false := by
  change scan (hit4) (19531953 :: downCost.drop 19) 2 46375448 18195645 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 19) 2 46375448 18195645
    (by decide) (by decide) down4Chunk15 down4Chunk16

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan (hit4) (downCost.drop 18) 1 27143014 37428079 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan (hit4) (downCost.drop 17) 2 46375448 18195645 = false := by
  change scan (hit4) (19232434 :: downCost.drop 18) 2 46375448 18195645 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 18) 2 46375448 18195645
    (by decide) (by decide) down4Chunk17 down4Chunk18

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan (hit4) (downCost.drop 17) 1 27634467 36936626 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan (hit4) (downCost.drop 16) 2 46375448 18195645 = false := by
  change scan (hit4) (18740981 :: downCost.drop 17) 2 46375448 18195645 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 17) 2 46375448 18195645
    (by decide) (by decide) down4Chunk19 down4Chunk20

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan (hit4) (downCost.drop 15) 3 64571093 0 = false := by
  change scan (hit4) (18195645 :: downCost.drop 16) 3 64571093 0 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 16) 3 64571093 0
    (by decide) (by decide) down4Chunk14 down4Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan (hit4) (downCost.drop 19) 2 46569854 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan (hit4) (downCost.drop 19) 1 27037901 37533192 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan (hit4) (downCost.drop 18) 2 46569854 18001239 = false := by
  change scan (hit4) (19531953 :: downCost.drop 19) 2 46569854 18001239 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 19) 2 46569854 18001239
    (by decide) (by decide) down4Chunk23 down4Chunk24

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan (hit4) (downCost.drop 18) 1 27337420 37233673 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan (hit4) (downCost.drop 17) 2 46569854 18001239 = false := by
  change scan (hit4) (19232434 :: downCost.drop 18) 2 46569854 18001239 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 18) 2 46569854 18001239
    (by decide) (by decide) down4Chunk25 down4Chunk26

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk28 : scan (hit4) (downCost.drop 17) 1 27828873 36742220 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk29 : scan (hit4) (downCost.drop 16) 2 46569854 18001239 = false := by
  change scan (hit4) (18740981 :: downCost.drop 17) 2 46569854 18001239 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 17) 2 46569854 18001239
    (by decide) (by decide) down4Chunk27 down4Chunk28

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk30 : scan (hit4) (downCost.drop 16) 1 28374209 36196884 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk31 : scan (hit4) (downCost.drop 15) 2 46569854 18001239 = false := by
  change scan (hit4) (18195645 :: downCost.drop 16) 2 46569854 18001239 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 16) 2 46569854 18001239
    (by decide) (by decide) down4Chunk29 down4Chunk30

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk32 : scan (hit4) (downCost.drop 14) 3 64571093 0 = false := by
  change scan (hit4) (18001239 :: downCost.drop 15) 3 64571093 0 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 15) 3 64571093 0
    (by decide) (by decide) down4Chunk22 down4Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk33 : scan (hit4) (downCost.drop 19) 2 47643105 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk34 : scan (hit4) (downCost.drop 19) 1 28111152 36459941 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk35 : scan (hit4) (downCost.drop 18) 2 47643105 16927988 = false := by
  change scan (hit4) (19531953 :: downCost.drop 19) 2 47643105 16927988 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 19) 2 47643105 16927988
    (by decide) (by decide) down4Chunk33 down4Chunk34

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk36 : scan (hit4) (downCost.drop 18) 1 28410671 36160422 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk37 : scan (hit4) (downCost.drop 17) 2 47643105 16927988 = false := by
  change scan (hit4) (19232434 :: downCost.drop 18) 2 47643105 16927988 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 18) 2 47643105 16927988
    (by decide) (by decide) down4Chunk35 down4Chunk36

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk38 : scan (hit4) (downCost.drop 17) 1 28902124 35668969 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk39 : scan (hit4) (downCost.drop 16) 2 47643105 16927988 = false := by
  change scan (hit4) (18740981 :: downCost.drop 17) 2 47643105 16927988 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 17) 2 47643105 16927988
    (by decide) (by decide) down4Chunk37 down4Chunk38

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk40 : scan (hit4) (downCost.drop 16) 1 29447460 35123633 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk41 : scan (hit4) (downCost.drop 15) 2 47643105 16927988 = false := by
  change scan (hit4) (18195645 :: downCost.drop 16) 2 47643105 16927988 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 16) 2 47643105 16927988
    (by decide) (by decide) down4Chunk39 down4Chunk40

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk42 : scan (hit4) (downCost.drop 15) 1 29641866 34929227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk43 : scan (hit4) (downCost.drop 14) 2 47643105 16927988 = false := by
  change scan (hit4) (18001239 :: downCost.drop 15) 2 47643105 16927988 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 15) 2 47643105 16927988
    (by decide) (by decide) down4Chunk41 down4Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk44 : scan (hit4) (downCost.drop 13) 3 64571093 0 = false := by
  change scan (hit4) (16927988 :: downCost.drop 14) 3 64571093 0 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 14) 3 64571093 0
    (by decide) (by decide) down4Chunk32 down4Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk45 : scan (hit4) (downCost.drop 19) 2 47879041 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk46 : scan (hit4) (downCost.drop 19) 1 28347088 36224005 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk47 : scan (hit4) (downCost.drop 18) 2 47879041 16692052 = false := by
  change scan (hit4) (19531953 :: downCost.drop 19) 2 47879041 16692052 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 19) 2 47879041 16692052
    (by decide) (by decide) down4Chunk45 down4Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk48 : scan (hit4) (downCost.drop 18) 1 28646607 35924486 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk49 : scan (hit4) (downCost.drop 17) 2 47879041 16692052 = false := by
  change scan (hit4) (19232434 :: downCost.drop 18) 2 47879041 16692052 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 18) 2 47879041 16692052
    (by decide) (by decide) down4Chunk47 down4Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk50 : scan (hit4) (downCost.drop 17) 1 29138060 35433033 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk51 : scan (hit4) (downCost.drop 16) 2 47879041 16692052 = false := by
  change scan (hit4) (18740981 :: downCost.drop 17) 2 47879041 16692052 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 17) 2 47879041 16692052
    (by decide) (by decide) down4Chunk49 down4Chunk50

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk52 : scan (hit4) (downCost.drop 16) 1 29683396 34887697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk53 : scan (hit4) (downCost.drop 15) 2 47879041 16692052 = false := by
  change scan (hit4) (18195645 :: downCost.drop 16) 2 47879041 16692052 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 16) 2 47879041 16692052
    (by decide) (by decide) down4Chunk51 down4Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk54 : scan (hit4) (downCost.drop 15) 1 29877802 34693291 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk55 : scan (hit4) (downCost.drop 14) 2 47879041 16692052 = false := by
  change scan (hit4) (18001239 :: downCost.drop 15) 2 47879041 16692052 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 15) 2 47879041 16692052
    (by decide) (by decide) down4Chunk53 down4Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk56 : scan (hit4) (downCost.drop 14) 1 30951053 33620040 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk57 : scan (hit4) (downCost.drop 13) 2 47879041 16692052 = false := by
  change scan (hit4) (16927988 :: downCost.drop 14) 2 47879041 16692052 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 14) 2 47879041 16692052
    (by decide) (by decide) down4Chunk55 down4Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk58 : scan (hit4) (downCost.drop 12) 3 64571093 0 = false := by
  change scan (hit4) (16692052 :: downCost.drop 13) 3 64571093 0 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 13) 3 64571093 0
    (by decide) (by decide) down4Chunk44 down4Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk59 : scan (hit4) (downCost.drop 19) 2 48373418 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk60 : scan (hit4) (downCost.drop 19) 1 28841465 35729628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk61 : scan (hit4) (downCost.drop 18) 2 48373418 16197675 = false := by
  change scan (hit4) (19531953 :: downCost.drop 19) 2 48373418 16197675 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 19) 2 48373418 16197675
    (by decide) (by decide) down4Chunk59 down4Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk62 : scan (hit4) (downCost.drop 18) 1 29140984 35430109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk63 : scan (hit4) (downCost.drop 17) 2 48373418 16197675 = false := by
  change scan (hit4) (19232434 :: downCost.drop 18) 2 48373418 16197675 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 18) 2 48373418 16197675
    (by decide) (by decide) down4Chunk61 down4Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk64 : scan (hit4) (downCost.drop 17) 1 29632437 34938656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk65 : scan (hit4) (downCost.drop 16) 2 48373418 16197675 = false := by
  change scan (hit4) (18740981 :: downCost.drop 17) 2 48373418 16197675 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 17) 2 48373418 16197675
    (by decide) (by decide) down4Chunk63 down4Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk66 : scan (hit4) (downCost.drop 16) 1 30177773 34393320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk67 : scan (hit4) (downCost.drop 15) 2 48373418 16197675 = false := by
  change scan (hit4) (18195645 :: downCost.drop 16) 2 48373418 16197675 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 16) 2 48373418 16197675
    (by decide) (by decide) down4Chunk65 down4Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk68 : scan (hit4) (downCost.drop 15) 1 30372179 34198914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk69 : scan (hit4) (downCost.drop 14) 2 48373418 16197675 = false := by
  change scan (hit4) (18001239 :: downCost.drop 15) 2 48373418 16197675 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 15) 2 48373418 16197675
    (by decide) (by decide) down4Chunk67 down4Chunk68

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk70 : scan (hit4) (downCost.drop 14) 1 31445430 33125663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk71 : scan (hit4) (downCost.drop 13) 2 48373418 16197675 = false := by
  change scan (hit4) (16927988 :: downCost.drop 14) 2 48373418 16197675 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 14) 2 48373418 16197675
    (by decide) (by decide) down4Chunk69 down4Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk72 : scan (hit4) (downCost.drop 13) 1 31681366 32889727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk73 : scan (hit4) (downCost.drop 12) 2 48373418 16197675 = false := by
  change scan (hit4) (16692052 :: downCost.drop 13) 2 48373418 16197675 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 13) 2 48373418 16197675
    (by decide) (by decide) down4Chunk71 down4Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk74 : scan (hit4) (downCost.drop 11) 3 64571093 0 = false := by
  change scan (hit4) (16197675 :: downCost.drop 12) 3 64571093 0 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 12) 3 64571093 0
    (by decide) (by decide) down4Chunk58 down4Chunk73

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk75 : scan (hit4) (downCost.drop 19) 2 48632171 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk76 : scan (hit4) (downCost.drop 19) 1 29100218 35470875 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk77 : scan (hit4) (downCost.drop 18) 2 48632171 15938922 = false := by
  change scan (hit4) (19531953 :: downCost.drop 19) 2 48632171 15938922 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 19) 2 48632171 15938922
    (by decide) (by decide) down4Chunk75 down4Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk78 : scan (hit4) (downCost.drop 18) 1 29399737 35171356 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk79 : scan (hit4) (downCost.drop 17) 2 48632171 15938922 = false := by
  change scan (hit4) (19232434 :: downCost.drop 18) 2 48632171 15938922 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 18) 2 48632171 15938922
    (by decide) (by decide) down4Chunk77 down4Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk80 : scan (hit4) (downCost.drop 17) 1 29891190 34679903 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk81 : scan (hit4) (downCost.drop 16) 2 48632171 15938922 = false := by
  change scan (hit4) (18740981 :: downCost.drop 17) 2 48632171 15938922 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 17) 2 48632171 15938922
    (by decide) (by decide) down4Chunk79 down4Chunk80

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk82 : scan (hit4) (downCost.drop 16) 1 30436526 34134567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk83 : scan (hit4) (downCost.drop 15) 2 48632171 15938922 = false := by
  change scan (hit4) (18195645 :: downCost.drop 16) 2 48632171 15938922 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 16) 2 48632171 15938922
    (by decide) (by decide) down4Chunk81 down4Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk84 : scan (hit4) (downCost.drop 15) 1 30630932 33940161 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk85 : scan (hit4) (downCost.drop 14) 2 48632171 15938922 = false := by
  change scan (hit4) (18001239 :: downCost.drop 15) 2 48632171 15938922 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 15) 2 48632171 15938922
    (by decide) (by decide) down4Chunk83 down4Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk86 : scan (hit4) (downCost.drop 14) 1 31704183 32866910 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk87 : scan (hit4) (downCost.drop 13) 2 48632171 15938922 = false := by
  change scan (hit4) (16927988 :: downCost.drop 14) 2 48632171 15938922 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 14) 2 48632171 15938922
    (by decide) (by decide) down4Chunk85 down4Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk88 : scan (hit4) (downCost.drop 13) 1 31940119 32630974 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk89 : scan (hit4) (downCost.drop 12) 2 48632171 15938922 = false := by
  change scan (hit4) (16692052 :: downCost.drop 13) 2 48632171 15938922 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 13) 2 48632171 15938922
    (by decide) (by decide) down4Chunk87 down4Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk90 : scan (hit4) (downCost.drop 12) 1 32434496 32136597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk91 : scan (hit4) (downCost.drop 11) 2 48632171 15938922 = false := by
  change scan (hit4) (16197675 :: downCost.drop 12) 2 48632171 15938922 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 12) 2 48632171 15938922
    (by decide) (by decide) down4Chunk89 down4Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk92 : scan (hit4) (downCost.drop 10) 3 64571093 0 = false := by
  change scan (hit4) (15938922 :: downCost.drop 11) 3 64571093 0 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 11) 3 64571093 0
    (by decide) (by decide) down4Chunk74 down4Chunk91

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk93 : scan (hit4) (downCost.drop 19) 2 50356672 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk94 : scan (hit4) (downCost.drop 19) 1 30824719 33746374 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk95 : scan (hit4) (downCost.drop 18) 2 50356672 14214421 = false := by
  change scan (hit4) (19531953 :: downCost.drop 19) 2 50356672 14214421 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 19) 2 50356672 14214421
    (by decide) (by decide) down4Chunk93 down4Chunk94

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk96 : scan (hit4) (downCost.drop 18) 1 31124238 33446855 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk97 : scan (hit4) (downCost.drop 17) 2 50356672 14214421 = false := by
  change scan (hit4) (19232434 :: downCost.drop 18) 2 50356672 14214421 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 18) 2 50356672 14214421
    (by decide) (by decide) down4Chunk95 down4Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk98 : scan (hit4) (downCost.drop 17) 1 31615691 32955402 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk99 : scan (hit4) (downCost.drop 16) 2 50356672 14214421 = false := by
  change scan (hit4) (18740981 :: downCost.drop 17) 2 50356672 14214421 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 17) 2 50356672 14214421
    (by decide) (by decide) down4Chunk97 down4Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk100 : scan (hit4) (downCost.drop 16) 1 32161027 32410066 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk101 : scan (hit4) (downCost.drop 15) 2 50356672 14214421 = false := by
  change scan (hit4) (18195645 :: downCost.drop 16) 2 50356672 14214421 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 16) 2 50356672 14214421
    (by decide) (by decide) down4Chunk99 down4Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk102 : scan (hit4) (downCost.drop 15) 1 32355433 32215660 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk103 : scan (hit4) (downCost.drop 14) 2 50356672 14214421 = false := by
  change scan (hit4) (18001239 :: downCost.drop 15) 2 50356672 14214421 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 15) 2 50356672 14214421
    (by decide) (by decide) down4Chunk101 down4Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk104 : scan (hit4) (downCost.drop 14) 1 33428684 31142409 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk105 : scan (hit4) (downCost.drop 13) 2 50356672 14214421 = false := by
  change scan (hit4) (16927988 :: downCost.drop 14) 2 50356672 14214421 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 14) 2 50356672 14214421
    (by decide) (by decide) down4Chunk103 down4Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk106 : scan (hit4) (downCost.drop 13) 1 33664620 30906473 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk107 : scan (hit4) (downCost.drop 12) 2 50356672 14214421 = false := by
  change scan (hit4) (16692052 :: downCost.drop 13) 2 50356672 14214421 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 13) 2 50356672 14214421
    (by decide) (by decide) down4Chunk105 down4Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk108 : scan (hit4) (downCost.drop 12) 1 34158997 30412096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk109 : scan (hit4) (downCost.drop 11) 2 50356672 14214421 = false := by
  change scan (hit4) (16197675 :: downCost.drop 12) 2 50356672 14214421 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 12) 2 50356672 14214421
    (by decide) (by decide) down4Chunk107 down4Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk110 : scan (hit4) (downCost.drop 11) 1 34417750 30153343 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk111 : scan (hit4) (downCost.drop 10) 2 50356672 14214421 = false := by
  change scan (hit4) (15938922 :: downCost.drop 11) 2 50356672 14214421 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 11) 2 50356672 14214421
    (by decide) (by decide) down4Chunk109 down4Chunk110

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk112 : scan (hit4) (downCost.drop 9) 3 64571093 0 = false := by
  change scan (hit4) (14214421 :: downCost.drop 10) 3 64571093 0 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 10) 3 64571093 0
    (by decide) (by decide) down4Chunk92 down4Chunk111

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk113 : scan (hit4) (downCost.drop 19) 2 52401897 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk114 : scan (hit4) (downCost.drop 19) 1 32869944 31701149 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk115 : scan (hit4) (downCost.drop 18) 2 52401897 12169196 = false := by
  change scan (hit4) (19531953 :: downCost.drop 19) 2 52401897 12169196 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 19) 2 52401897 12169196
    (by decide) (by decide) down4Chunk113 down4Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk116 : scan (hit4) (downCost.drop 18) 1 33169463 31401630 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk117 : scan (hit4) (downCost.drop 17) 2 52401897 12169196 = false := by
  change scan (hit4) (19232434 :: downCost.drop 18) 2 52401897 12169196 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 18) 2 52401897 12169196
    (by decide) (by decide) down4Chunk115 down4Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk118 : scan (hit4) (downCost.drop 17) 1 33660916 30910177 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk119 : scan (hit4) (downCost.drop 16) 2 52401897 12169196 = false := by
  change scan (hit4) (18740981 :: downCost.drop 17) 2 52401897 12169196 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 17) 2 52401897 12169196
    (by decide) (by decide) down4Chunk117 down4Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk120 : scan (hit4) (downCost.drop 16) 1 34206252 30364841 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk121 : scan (hit4) (downCost.drop 15) 2 52401897 12169196 = false := by
  change scan (hit4) (18195645 :: downCost.drop 16) 2 52401897 12169196 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 16) 2 52401897 12169196
    (by decide) (by decide) down4Chunk119 down4Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk122 : scan (hit4) (downCost.drop 15) 1 34400658 30170435 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk123 : scan (hit4) (downCost.drop 14) 2 52401897 12169196 = false := by
  change scan (hit4) (18001239 :: downCost.drop 15) 2 52401897 12169196 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 15) 2 52401897 12169196
    (by decide) (by decide) down4Chunk121 down4Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk124 : scan (hit4) (downCost.drop 14) 1 35473909 29097184 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk125 : scan (hit4) (downCost.drop 13) 2 52401897 12169196 = false := by
  change scan (hit4) (16927988 :: downCost.drop 14) 2 52401897 12169196 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 14) 2 52401897 12169196
    (by decide) (by decide) down4Chunk123 down4Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk126 : scan (hit4) (downCost.drop 13) 1 35709845 28861248 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk127 : scan (hit4) (downCost.drop 12) 2 52401897 12169196 = false := by
  change scan (hit4) (16692052 :: downCost.drop 13) 2 52401897 12169196 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 13) 2 52401897 12169196
    (by decide) (by decide) down4Chunk125 down4Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk128 : scan (hit4) (downCost.drop 12) 1 36204222 28366871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk129 : scan (hit4) (downCost.drop 11) 2 52401897 12169196 = false := by
  change scan (hit4) (16197675 :: downCost.drop 12) 2 52401897 12169196 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 12) 2 52401897 12169196
    (by decide) (by decide) down4Chunk127 down4Chunk128

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk130 : scan (hit4) (downCost.drop 11) 1 36462975 28108118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk131 : scan (hit4) (downCost.drop 10) 2 52401897 12169196 = false := by
  change scan (hit4) (15938922 :: downCost.drop 11) 2 52401897 12169196 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 11) 2 52401897 12169196
    (by decide) (by decide) down4Chunk129 down4Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk132 : scan (hit4) (downCost.drop 10) 1 38187476 26383617 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk133 : scan (hit4) (downCost.drop 9) 2 52401897 12169196 = false := by
  change scan (hit4) (14214421 :: downCost.drop 10) 2 52401897 12169196 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 10) 2 52401897 12169196
    (by decide) (by decide) down4Chunk131 down4Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk134 : scan (hit4) (downCost.drop 8) 3 64571093 0 = false := by
  change scan (hit4) (12169196 :: downCost.drop 9) 3 64571093 0 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 9) 3 64571093 0
    (by decide) (by decide) down4Chunk112 down4Chunk133

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk135 : scan (hit4) (downCost.drop 19) 2 53161332 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk136 : scan (hit4) (downCost.drop 19) 1 33629379 30941714 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk137 : scan (hit4) (downCost.drop 18) 2 53161332 11409761 = false := by
  change scan (hit4) (19531953 :: downCost.drop 19) 2 53161332 11409761 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 19) 2 53161332 11409761
    (by decide) (by decide) down4Chunk135 down4Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk138 : scan (hit4) (downCost.drop 18) 1 33928898 30642195 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk139 : scan (hit4) (downCost.drop 17) 2 53161332 11409761 = false := by
  change scan (hit4) (19232434 :: downCost.drop 18) 2 53161332 11409761 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 18) 2 53161332 11409761
    (by decide) (by decide) down4Chunk137 down4Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk140 : scan (hit4) (downCost.drop 17) 1 34420351 30150742 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk141 : scan (hit4) (downCost.drop 16) 2 53161332 11409761 = false := by
  change scan (hit4) (18740981 :: downCost.drop 17) 2 53161332 11409761 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 17) 2 53161332 11409761
    (by decide) (by decide) down4Chunk139 down4Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk142 : scan (hit4) (downCost.drop 16) 1 34965687 29605406 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk143 : scan (hit4) (downCost.drop 15) 2 53161332 11409761 = false := by
  change scan (hit4) (18195645 :: downCost.drop 16) 2 53161332 11409761 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 16) 2 53161332 11409761
    (by decide) (by decide) down4Chunk141 down4Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk144 : scan (hit4) (downCost.drop 15) 1 35160093 29411000 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk145 : scan (hit4) (downCost.drop 14) 2 53161332 11409761 = false := by
  change scan (hit4) (18001239 :: downCost.drop 15) 2 53161332 11409761 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 15) 2 53161332 11409761
    (by decide) (by decide) down4Chunk143 down4Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk146 : scan (hit4) (downCost.drop 14) 1 36233344 28337749 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk147 : scan (hit4) (downCost.drop 13) 2 53161332 11409761 = false := by
  change scan (hit4) (16927988 :: downCost.drop 14) 2 53161332 11409761 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 14) 2 53161332 11409761
    (by decide) (by decide) down4Chunk145 down4Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk148 : scan (hit4) (downCost.drop 13) 1 36469280 28101813 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk149 : scan (hit4) (downCost.drop 12) 2 53161332 11409761 = false := by
  change scan (hit4) (16692052 :: downCost.drop 13) 2 53161332 11409761 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 13) 2 53161332 11409761
    (by decide) (by decide) down4Chunk147 down4Chunk148

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk150 : scan (hit4) (downCost.drop 12) 1 36963657 27607436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk151 : scan (hit4) (downCost.drop 11) 2 53161332 11409761 = false := by
  change scan (hit4) (16197675 :: downCost.drop 12) 2 53161332 11409761 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 12) 2 53161332 11409761
    (by decide) (by decide) down4Chunk149 down4Chunk150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk152 : scan (hit4) (downCost.drop 11) 1 37222410 27348683 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk153 : scan (hit4) (downCost.drop 10) 2 53161332 11409761 = false := by
  change scan (hit4) (15938922 :: downCost.drop 11) 2 53161332 11409761 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 11) 2 53161332 11409761
    (by decide) (by decide) down4Chunk151 down4Chunk152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk154 : scan (hit4) (downCost.drop 10) 1 38946911 25624182 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk155 : scan (hit4) (downCost.drop 9) 2 53161332 11409761 = false := by
  change scan (hit4) (14214421 :: downCost.drop 10) 2 53161332 11409761 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 10) 2 53161332 11409761
    (by decide) (by decide) down4Chunk153 down4Chunk154

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk156 : scan (hit4) (downCost.drop 9) 1 40992136 23578957 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk157 : scan (hit4) (downCost.drop 8) 2 53161332 11409761 = false := by
  change scan (hit4) (12169196 :: downCost.drop 9) 2 53161332 11409761 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 9) 2 53161332 11409761
    (by decide) (by decide) down4Chunk155 down4Chunk156

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk158 : scan (hit4) (downCost.drop 7) 3 64571093 0 = false := by
  change scan (hit4) (11409761 :: downCost.drop 8) 3 64571093 0 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 8) 3 64571093 0
    (by decide) (by decide) down4Chunk134 down4Chunk157

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk159 : scan (hit4) (downCost.drop 19) 2 53556418 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk160 : scan (hit4) (downCost.drop 19) 1 34024465 30546628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk161 : scan (hit4) (downCost.drop 18) 2 53556418 11014675 = false := by
  change scan (hit4) (19531953 :: downCost.drop 19) 2 53556418 11014675 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 19) 2 53556418 11014675
    (by decide) (by decide) down4Chunk159 down4Chunk160

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk162 : scan (hit4) (downCost.drop 18) 1 34323984 30247109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk163 : scan (hit4) (downCost.drop 17) 2 53556418 11014675 = false := by
  change scan (hit4) (19232434 :: downCost.drop 18) 2 53556418 11014675 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 18) 2 53556418 11014675
    (by decide) (by decide) down4Chunk161 down4Chunk162

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk164 : scan (hit4) (downCost.drop 17) 1 34815437 29755656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk165 : scan (hit4) (downCost.drop 16) 2 53556418 11014675 = false := by
  change scan (hit4) (18740981 :: downCost.drop 17) 2 53556418 11014675 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 17) 2 53556418 11014675
    (by decide) (by decide) down4Chunk163 down4Chunk164

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk166 : scan (hit4) (downCost.drop 16) 1 35360773 29210320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk167 : scan (hit4) (downCost.drop 15) 2 53556418 11014675 = false := by
  change scan (hit4) (18195645 :: downCost.drop 16) 2 53556418 11014675 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 16) 2 53556418 11014675
    (by decide) (by decide) down4Chunk165 down4Chunk166

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk168 : scan (hit4) (downCost.drop 15) 1 35555179 29015914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk169 : scan (hit4) (downCost.drop 14) 2 53556418 11014675 = false := by
  change scan (hit4) (18001239 :: downCost.drop 15) 2 53556418 11014675 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 15) 2 53556418 11014675
    (by decide) (by decide) down4Chunk167 down4Chunk168

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk170 : scan (hit4) (downCost.drop 14) 1 36628430 27942663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk171 : scan (hit4) (downCost.drop 13) 2 53556418 11014675 = false := by
  change scan (hit4) (16927988 :: downCost.drop 14) 2 53556418 11014675 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 14) 2 53556418 11014675
    (by decide) (by decide) down4Chunk169 down4Chunk170

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk172 : scan (hit4) (downCost.drop 13) 1 36864366 27706727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk173 : scan (hit4) (downCost.drop 12) 2 53556418 11014675 = false := by
  change scan (hit4) (16692052 :: downCost.drop 13) 2 53556418 11014675 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 13) 2 53556418 11014675
    (by decide) (by decide) down4Chunk171 down4Chunk172

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk174 : scan (hit4) (downCost.drop 12) 1 37358743 27212350 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk175 : scan (hit4) (downCost.drop 11) 2 53556418 11014675 = false := by
  change scan (hit4) (16197675 :: downCost.drop 12) 2 53556418 11014675 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 12) 2 53556418 11014675
    (by decide) (by decide) down4Chunk173 down4Chunk174

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk176 : scan (hit4) (downCost.drop 11) 1 37617496 26953597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk177 : scan (hit4) (downCost.drop 10) 2 53556418 11014675 = false := by
  change scan (hit4) (15938922 :: downCost.drop 11) 2 53556418 11014675 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 11) 2 53556418 11014675
    (by decide) (by decide) down4Chunk175 down4Chunk176

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk178 : scan (hit4) (downCost.drop 10) 1 39341997 25229096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk179 : scan (hit4) (downCost.drop 9) 2 53556418 11014675 = false := by
  change scan (hit4) (14214421 :: downCost.drop 10) 2 53556418 11014675 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 10) 2 53556418 11014675
    (by decide) (by decide) down4Chunk177 down4Chunk178

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk180 : scan (hit4) (downCost.drop 9) 1 41387222 23183871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk181 : scan (hit4) (downCost.drop 8) 2 53556418 11014675 = false := by
  change scan (hit4) (12169196 :: downCost.drop 9) 2 53556418 11014675 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 9) 2 53556418 11014675
    (by decide) (by decide) down4Chunk179 down4Chunk180

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk182 : scan (hit4) (downCost.drop 8) 1 42146657 22424436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk183 : scan (hit4) (downCost.drop 7) 2 53556418 11014675 = false := by
  change scan (hit4) (11409761 :: downCost.drop 8) 2 53556418 11014675 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 8) 2 53556418 11014675
    (by decide) (by decide) down4Chunk181 down4Chunk182

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk184 : scan (hit4) (downCost.drop 6) 3 64571093 0 = false := by
  change scan (hit4) (11014675 :: downCost.drop 7) 3 64571093 0 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 7) 3 64571093 0
    (by decide) (by decide) down4Chunk158 down4Chunk183

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk185 : scan (hit4) (downCost.drop 19) 2 54378239 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk186 : scan (hit4) (downCost.drop 19) 1 34846286 29724807 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk187 : scan (hit4) (downCost.drop 18) 2 54378239 10192854 = false := by
  change scan (hit4) (19531953 :: downCost.drop 19) 2 54378239 10192854 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 19) 2 54378239 10192854
    (by decide) (by decide) down4Chunk185 down4Chunk186

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk188 : scan (hit4) (downCost.drop 18) 1 35145805 29425288 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk189 : scan (hit4) (downCost.drop 17) 2 54378239 10192854 = false := by
  change scan (hit4) (19232434 :: downCost.drop 18) 2 54378239 10192854 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 18) 2 54378239 10192854
    (by decide) (by decide) down4Chunk187 down4Chunk188

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk190 : scan (hit4) (downCost.drop 17) 1 35637258 28933835 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk191 : scan (hit4) (downCost.drop 16) 2 54378239 10192854 = false := by
  change scan (hit4) (18740981 :: downCost.drop 17) 2 54378239 10192854 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 17) 2 54378239 10192854
    (by decide) (by decide) down4Chunk189 down4Chunk190

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk192 : scan (hit4) (downCost.drop 16) 1 36182594 28388499 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk193 : scan (hit4) (downCost.drop 15) 2 54378239 10192854 = false := by
  change scan (hit4) (18195645 :: downCost.drop 16) 2 54378239 10192854 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 16) 2 54378239 10192854
    (by decide) (by decide) down4Chunk191 down4Chunk192

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk194 : scan (hit4) (downCost.drop 15) 1 36377000 28194093 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk195 : scan (hit4) (downCost.drop 14) 2 54378239 10192854 = false := by
  change scan (hit4) (18001239 :: downCost.drop 15) 2 54378239 10192854 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 15) 2 54378239 10192854
    (by decide) (by decide) down4Chunk193 down4Chunk194

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk196 : scan (hit4) (downCost.drop 14) 1 37450251 27120842 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk197 : scan (hit4) (downCost.drop 13) 2 54378239 10192854 = false := by
  change scan (hit4) (16927988 :: downCost.drop 14) 2 54378239 10192854 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 14) 2 54378239 10192854
    (by decide) (by decide) down4Chunk195 down4Chunk196

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk198 : scan (hit4) (downCost.drop 13) 1 37686187 26884906 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk199 : scan (hit4) (downCost.drop 12) 2 54378239 10192854 = false := by
  change scan (hit4) (16692052 :: downCost.drop 13) 2 54378239 10192854 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 13) 2 54378239 10192854
    (by decide) (by decide) down4Chunk197 down4Chunk198

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk200 : scan (hit4) (downCost.drop 12) 1 38180564 26390529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk201 : scan (hit4) (downCost.drop 11) 2 54378239 10192854 = false := by
  change scan (hit4) (16197675 :: downCost.drop 12) 2 54378239 10192854 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 12) 2 54378239 10192854
    (by decide) (by decide) down4Chunk199 down4Chunk200

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk202 : scan (hit4) (downCost.drop 11) 1 38439317 26131776 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk203 : scan (hit4) (downCost.drop 10) 2 54378239 10192854 = false := by
  change scan (hit4) (15938922 :: downCost.drop 11) 2 54378239 10192854 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 11) 2 54378239 10192854
    (by decide) (by decide) down4Chunk201 down4Chunk202

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk204 : scan (hit4) (downCost.drop 10) 1 40163818 24407275 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk205 : scan (hit4) (downCost.drop 9) 2 54378239 10192854 = false := by
  change scan (hit4) (14214421 :: downCost.drop 10) 2 54378239 10192854 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 10) 2 54378239 10192854
    (by decide) (by decide) down4Chunk203 down4Chunk204

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk206 : scan (hit4) (downCost.drop 9) 1 42209043 22362050 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk207 : scan (hit4) (downCost.drop 8) 2 54378239 10192854 = false := by
  change scan (hit4) (12169196 :: downCost.drop 9) 2 54378239 10192854 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 9) 2 54378239 10192854
    (by decide) (by decide) down4Chunk205 down4Chunk206

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk208 : scan (hit4) (downCost.drop 8) 1 42968478 21602615 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk209 : scan (hit4) (downCost.drop 7) 2 54378239 10192854 = false := by
  change scan (hit4) (11409761 :: downCost.drop 8) 2 54378239 10192854 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 8) 2 54378239 10192854
    (by decide) (by decide) down4Chunk207 down4Chunk208

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk210 : scan (hit4) (downCost.drop 7) 1 43363564 21207529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk211 : scan (hit4) (downCost.drop 6) 2 54378239 10192854 = false := by
  change scan (hit4) (11014675 :: downCost.drop 7) 2 54378239 10192854 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 7) 2 54378239 10192854
    (by decide) (by decide) down4Chunk209 down4Chunk210

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk212 : scan (hit4) (downCost.drop 5) 3 64571093 0 = false := by
  change scan (hit4) (10192854 :: downCost.drop 6) 3 64571093 0 = false
  exact scan_reassemble (hit4) 10192854 (downCost.drop 6) 3 64571093 0
    (by decide) (by decide) down4Chunk184 down4Chunk211

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk213 : scan (hit4) (downCost.drop 19) 2 55692877 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk214 : scan (hit4) (downCost.drop 19) 1 36160924 28410169 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk215 : scan (hit4) (downCost.drop 18) 2 55692877 8878216 = false := by
  change scan (hit4) (19531953 :: downCost.drop 19) 2 55692877 8878216 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 19) 2 55692877 8878216
    (by decide) (by decide) down4Chunk213 down4Chunk214

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk216 : scan (hit4) (downCost.drop 18) 1 36460443 28110650 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk217 : scan (hit4) (downCost.drop 17) 2 55692877 8878216 = false := by
  change scan (hit4) (19232434 :: downCost.drop 18) 2 55692877 8878216 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 18) 2 55692877 8878216
    (by decide) (by decide) down4Chunk215 down4Chunk216

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk218 : scan (hit4) (downCost.drop 17) 1 36951896 27619197 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk219 : scan (hit4) (downCost.drop 16) 2 55692877 8878216 = false := by
  change scan (hit4) (18740981 :: downCost.drop 17) 2 55692877 8878216 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 17) 2 55692877 8878216
    (by decide) (by decide) down4Chunk217 down4Chunk218

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk220 : scan (hit4) (downCost.drop 16) 1 37497232 27073861 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk221 : scan (hit4) (downCost.drop 15) 2 55692877 8878216 = false := by
  change scan (hit4) (18195645 :: downCost.drop 16) 2 55692877 8878216 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 16) 2 55692877 8878216
    (by decide) (by decide) down4Chunk219 down4Chunk220

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk222 : scan (hit4) (downCost.drop 15) 1 37691638 26879455 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk223 : scan (hit4) (downCost.drop 14) 2 55692877 8878216 = false := by
  change scan (hit4) (18001239 :: downCost.drop 15) 2 55692877 8878216 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 15) 2 55692877 8878216
    (by decide) (by decide) down4Chunk221 down4Chunk222

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk224 : scan (hit4) (downCost.drop 14) 1 38764889 25806204 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk225 : scan (hit4) (downCost.drop 13) 2 55692877 8878216 = false := by
  change scan (hit4) (16927988 :: downCost.drop 14) 2 55692877 8878216 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 14) 2 55692877 8878216
    (by decide) (by decide) down4Chunk223 down4Chunk224

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk226 : scan (hit4) (downCost.drop 13) 1 39000825 25570268 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk227 : scan (hit4) (downCost.drop 12) 2 55692877 8878216 = false := by
  change scan (hit4) (16692052 :: downCost.drop 13) 2 55692877 8878216 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 13) 2 55692877 8878216
    (by decide) (by decide) down4Chunk225 down4Chunk226

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk228 : scan (hit4) (downCost.drop 12) 1 39495202 25075891 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk229 : scan (hit4) (downCost.drop 11) 2 55692877 8878216 = false := by
  change scan (hit4) (16197675 :: downCost.drop 12) 2 55692877 8878216 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 12) 2 55692877 8878216
    (by decide) (by decide) down4Chunk227 down4Chunk228

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk230 : scan (hit4) (downCost.drop 11) 1 39753955 24817138 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk231 : scan (hit4) (downCost.drop 10) 2 55692877 8878216 = false := by
  change scan (hit4) (15938922 :: downCost.drop 11) 2 55692877 8878216 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 11) 2 55692877 8878216
    (by decide) (by decide) down4Chunk229 down4Chunk230

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk232 : scan (hit4) (downCost.drop 10) 1 41478456 23092637 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk233 : scan (hit4) (downCost.drop 9) 2 55692877 8878216 = false := by
  change scan (hit4) (14214421 :: downCost.drop 10) 2 55692877 8878216 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 10) 2 55692877 8878216
    (by decide) (by decide) down4Chunk231 down4Chunk232

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk234 : scan (hit4) (downCost.drop 9) 1 43523681 21047412 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk235 : scan (hit4) (downCost.drop 8) 2 55692877 8878216 = false := by
  change scan (hit4) (12169196 :: downCost.drop 9) 2 55692877 8878216 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 9) 2 55692877 8878216
    (by decide) (by decide) down4Chunk233 down4Chunk234

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk236 : scan (hit4) (downCost.drop 8) 1 44283116 20287977 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk237 : scan (hit4) (downCost.drop 7) 2 55692877 8878216 = false := by
  change scan (hit4) (11409761 :: downCost.drop 8) 2 55692877 8878216 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 8) 2 55692877 8878216
    (by decide) (by decide) down4Chunk235 down4Chunk236

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk238 : scan (hit4) (downCost.drop 7) 1 44678202 19892891 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk239 : scan (hit4) (downCost.drop 6) 2 55692877 8878216 = false := by
  change scan (hit4) (11014675 :: downCost.drop 7) 2 55692877 8878216 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 7) 2 55692877 8878216
    (by decide) (by decide) down4Chunk237 down4Chunk238

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk240 : scan (hit4) (downCost.drop 6) 1 45500023 19071070 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk241 : scan (hit4) (downCost.drop 5) 2 55692877 8878216 = false := by
  change scan (hit4) (10192854 :: downCost.drop 6) 2 55692877 8878216 = false
  exact scan_reassemble (hit4) 10192854 (downCost.drop 6) 2 55692877 8878216
    (by decide) (by decide) down4Chunk239 down4Chunk240

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk242 : scan (hit4) (downCost.drop 4) 3 64571093 0 = false := by
  change scan (hit4) (8878216 :: downCost.drop 5) 3 64571093 0 = false
  exact scan_reassemble (hit4) 8878216 (downCost.drop 5) 3 64571093 0
    (by decide) (by decide) down4Chunk212 down4Chunk241

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk243 : scan (hit4) (downCost.drop 19) 2 56153685 8417408 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk244 : scan (hit4) (downCost.drop 19) 1 36621732 27949361 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk245 : scan (hit4) (downCost.drop 18) 2 56153685 8417408 = false := by
  change scan (hit4) (19531953 :: downCost.drop 19) 2 56153685 8417408 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 19) 2 56153685 8417408
    (by decide) (by decide) down4Chunk243 down4Chunk244

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk246 : scan (hit4) (downCost.drop 18) 1 36921251 27649842 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk247 : scan (hit4) (downCost.drop 17) 2 56153685 8417408 = false := by
  change scan (hit4) (19232434 :: downCost.drop 18) 2 56153685 8417408 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 18) 2 56153685 8417408
    (by decide) (by decide) down4Chunk245 down4Chunk246

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk248 : scan (hit4) (downCost.drop 17) 1 37412704 27158389 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk249 : scan (hit4) (downCost.drop 16) 2 56153685 8417408 = false := by
  change scan (hit4) (18740981 :: downCost.drop 17) 2 56153685 8417408 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 17) 2 56153685 8417408
    (by decide) (by decide) down4Chunk247 down4Chunk248

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk250 : scan (hit4) (downCost.drop 16) 1 37958040 26613053 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk251 : scan (hit4) (downCost.drop 15) 2 56153685 8417408 = false := by
  change scan (hit4) (18195645 :: downCost.drop 16) 2 56153685 8417408 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 16) 2 56153685 8417408
    (by decide) (by decide) down4Chunk249 down4Chunk250

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk252 : scan (hit4) (downCost.drop 15) 1 38152446 26418647 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk253 : scan (hit4) (downCost.drop 14) 2 56153685 8417408 = false := by
  change scan (hit4) (18001239 :: downCost.drop 15) 2 56153685 8417408 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 15) 2 56153685 8417408
    (by decide) (by decide) down4Chunk251 down4Chunk252

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk254 : scan (hit4) (downCost.drop 14) 1 39225697 25345396 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk255 : scan (hit4) (downCost.drop 13) 2 56153685 8417408 = false := by
  change scan (hit4) (16927988 :: downCost.drop 14) 2 56153685 8417408 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 14) 2 56153685 8417408
    (by decide) (by decide) down4Chunk253 down4Chunk254

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk256 : scan (hit4) (downCost.drop 13) 1 39461633 25109460 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk257 : scan (hit4) (downCost.drop 12) 2 56153685 8417408 = false := by
  change scan (hit4) (16692052 :: downCost.drop 13) 2 56153685 8417408 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 13) 2 56153685 8417408
    (by decide) (by decide) down4Chunk255 down4Chunk256

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk258 : scan (hit4) (downCost.drop 12) 1 39956010 24615083 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk259 : scan (hit4) (downCost.drop 11) 2 56153685 8417408 = false := by
  change scan (hit4) (16197675 :: downCost.drop 12) 2 56153685 8417408 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 12) 2 56153685 8417408
    (by decide) (by decide) down4Chunk257 down4Chunk258

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk260 : scan (hit4) (downCost.drop 11) 1 40214763 24356330 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk261 : scan (hit4) (downCost.drop 10) 2 56153685 8417408 = false := by
  change scan (hit4) (15938922 :: downCost.drop 11) 2 56153685 8417408 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 11) 2 56153685 8417408
    (by decide) (by decide) down4Chunk259 down4Chunk260

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk262 : scan (hit4) (downCost.drop 10) 1 41939264 22631829 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk263 : scan (hit4) (downCost.drop 9) 2 56153685 8417408 = false := by
  change scan (hit4) (14214421 :: downCost.drop 10) 2 56153685 8417408 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 10) 2 56153685 8417408
    (by decide) (by decide) down4Chunk261 down4Chunk262

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk264 : scan (hit4) (downCost.drop 9) 1 43984489 20586604 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk265 : scan (hit4) (downCost.drop 8) 2 56153685 8417408 = false := by
  change scan (hit4) (12169196 :: downCost.drop 9) 2 56153685 8417408 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 9) 2 56153685 8417408
    (by decide) (by decide) down4Chunk263 down4Chunk264

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk266 : scan (hit4) (downCost.drop 8) 1 44743924 19827169 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk267 : scan (hit4) (downCost.drop 7) 2 56153685 8417408 = false := by
  change scan (hit4) (11409761 :: downCost.drop 8) 2 56153685 8417408 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 8) 2 56153685 8417408
    (by decide) (by decide) down4Chunk265 down4Chunk266

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk268 : scan (hit4) (downCost.drop 7) 1 45139010 19432083 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk269 : scan (hit4) (downCost.drop 6) 2 56153685 8417408 = false := by
  change scan (hit4) (11014675 :: downCost.drop 7) 2 56153685 8417408 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 7) 2 56153685 8417408
    (by decide) (by decide) down4Chunk267 down4Chunk268

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk270 : scan (hit4) (downCost.drop 6) 1 45960831 18610262 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk271 : scan (hit4) (downCost.drop 5) 2 56153685 8417408 = false := by
  change scan (hit4) (10192854 :: downCost.drop 6) 2 56153685 8417408 = false
  exact scan_reassemble (hit4) 10192854 (downCost.drop 6) 2 56153685 8417408
    (by decide) (by decide) down4Chunk269 down4Chunk270

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk272 : scan (hit4) (downCost.drop 5) 1 47275469 17295624 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk273 : scan (hit4) (downCost.drop 4) 2 56153685 8417408 = false := by
  change scan (hit4) (8878216 :: downCost.drop 5) 2 56153685 8417408 = false
  exact scan_reassemble (hit4) 8878216 (downCost.drop 5) 2 56153685 8417408
    (by decide) (by decide) down4Chunk271 down4Chunk272

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk274 : scan (hit4) (downCost.drop 3) 3 64571093 0 = false := by
  change scan (hit4) (8417408 :: downCost.drop 4) 3 64571093 0 = false
  exact scan_reassemble (hit4) 8417408 (downCost.drop 4) 3 64571093 0
    (by decide) (by decide) down4Chunk242 down4Chunk273

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk275 : scan (hit4) (downCost.drop 19) 2 58635866 5935227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk276 : scan (hit4) (downCost.drop 19) 1 39103913 25467180 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk277 : scan (hit4) (downCost.drop 18) 2 58635866 5935227 = false := by
  change scan (hit4) (19531953 :: downCost.drop 19) 2 58635866 5935227 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 19) 2 58635866 5935227
    (by decide) (by decide) down4Chunk275 down4Chunk276

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk278 : scan (hit4) (downCost.drop 18) 1 39403432 25167661 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk279 : scan (hit4) (downCost.drop 17) 2 58635866 5935227 = false := by
  change scan (hit4) (19232434 :: downCost.drop 18) 2 58635866 5935227 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 18) 2 58635866 5935227
    (by decide) (by decide) down4Chunk277 down4Chunk278

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk280 : scan (hit4) (downCost.drop 17) 1 39894885 24676208 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk281 : scan (hit4) (downCost.drop 16) 2 58635866 5935227 = false := by
  change scan (hit4) (18740981 :: downCost.drop 17) 2 58635866 5935227 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 17) 2 58635866 5935227
    (by decide) (by decide) down4Chunk279 down4Chunk280

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk282 : scan (hit4) (downCost.drop 16) 1 40440221 24130872 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk283 : scan (hit4) (downCost.drop 15) 2 58635866 5935227 = false := by
  change scan (hit4) (18195645 :: downCost.drop 16) 2 58635866 5935227 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 16) 2 58635866 5935227
    (by decide) (by decide) down4Chunk281 down4Chunk282

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk284 : scan (hit4) (downCost.drop 15) 1 40634627 23936466 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk285 : scan (hit4) (downCost.drop 14) 2 58635866 5935227 = false := by
  change scan (hit4) (18001239 :: downCost.drop 15) 2 58635866 5935227 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 15) 2 58635866 5935227
    (by decide) (by decide) down4Chunk283 down4Chunk284

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk286 : scan (hit4) (downCost.drop 14) 1 41707878 22863215 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk287 : scan (hit4) (downCost.drop 13) 2 58635866 5935227 = false := by
  change scan (hit4) (16927988 :: downCost.drop 14) 2 58635866 5935227 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 14) 2 58635866 5935227
    (by decide) (by decide) down4Chunk285 down4Chunk286

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk288 : scan (hit4) (downCost.drop 13) 1 41943814 22627279 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk289 : scan (hit4) (downCost.drop 12) 2 58635866 5935227 = false := by
  change scan (hit4) (16692052 :: downCost.drop 13) 2 58635866 5935227 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 13) 2 58635866 5935227
    (by decide) (by decide) down4Chunk287 down4Chunk288

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk290 : scan (hit4) (downCost.drop 12) 1 42438191 22132902 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk291 : scan (hit4) (downCost.drop 11) 2 58635866 5935227 = false := by
  change scan (hit4) (16197675 :: downCost.drop 12) 2 58635866 5935227 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 12) 2 58635866 5935227
    (by decide) (by decide) down4Chunk289 down4Chunk290

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk292 : scan (hit4) (downCost.drop 11) 1 42696944 21874149 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk293 : scan (hit4) (downCost.drop 10) 2 58635866 5935227 = false := by
  change scan (hit4) (15938922 :: downCost.drop 11) 2 58635866 5935227 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 11) 2 58635866 5935227
    (by decide) (by decide) down4Chunk291 down4Chunk292

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk294 : scan (hit4) (downCost.drop 10) 1 44421445 20149648 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk295 : scan (hit4) (downCost.drop 9) 2 58635866 5935227 = false := by
  change scan (hit4) (14214421 :: downCost.drop 10) 2 58635866 5935227 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 10) 2 58635866 5935227
    (by decide) (by decide) down4Chunk293 down4Chunk294

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk296 : scan (hit4) (downCost.drop 9) 1 46466670 18104423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk297 : scan (hit4) (downCost.drop 8) 2 58635866 5935227 = false := by
  change scan (hit4) (12169196 :: downCost.drop 9) 2 58635866 5935227 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 9) 2 58635866 5935227
    (by decide) (by decide) down4Chunk295 down4Chunk296

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk298 : scan (hit4) (downCost.drop 8) 1 47226105 17344988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk299 : scan (hit4) (downCost.drop 7) 2 58635866 5935227 = false := by
  change scan (hit4) (11409761 :: downCost.drop 8) 2 58635866 5935227 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 8) 2 58635866 5935227
    (by decide) (by decide) down4Chunk297 down4Chunk298

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk300 : scan (hit4) (downCost.drop 7) 1 47621191 16949902 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk301 : scan (hit4) (downCost.drop 6) 2 58635866 5935227 = false := by
  change scan (hit4) (11014675 :: downCost.drop 7) 2 58635866 5935227 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 7) 2 58635866 5935227
    (by decide) (by decide) down4Chunk299 down4Chunk300

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk302 : scan (hit4) (downCost.drop 6) 1 48443012 16128081 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk303 : scan (hit4) (downCost.drop 5) 2 58635866 5935227 = false := by
  change scan (hit4) (10192854 :: downCost.drop 6) 2 58635866 5935227 = false
  exact scan_reassemble (hit4) 10192854 (downCost.drop 6) 2 58635866 5935227
    (by decide) (by decide) down4Chunk301 down4Chunk302

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk304 : scan (hit4) (downCost.drop 5) 1 49757650 14813443 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk305 : scan (hit4) (downCost.drop 4) 2 58635866 5935227 = false := by
  change scan (hit4) (8878216 :: downCost.drop 5) 2 58635866 5935227 = false
  exact scan_reassemble (hit4) 8878216 (downCost.drop 5) 2 58635866 5935227
    (by decide) (by decide) down4Chunk303 down4Chunk304

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk306 : scan (hit4) (downCost.drop 4) 1 50218458 14352635 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk307 : scan (hit4) (downCost.drop 3) 2 58635866 5935227 = false := by
  change scan (hit4) (8417408 :: downCost.drop 4) 2 58635866 5935227 = false
  exact scan_reassemble (hit4) 8417408 (downCost.drop 4) 2 58635866 5935227
    (by decide) (by decide) down4Chunk305 down4Chunk306

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk308 : scan (hit4) (downCost.drop 2) 3 64571093 0 = false := by
  change scan (hit4) (5935227 :: downCost.drop 3) 3 64571093 0 = false
  exact scan_reassemble (hit4) 5935227 (downCost.drop 3) 3 64571093 0
    (by decide) (by decide) down4Chunk274 down4Chunk307

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk309 : scan (hit4) (downCost.drop 19) 2 60274801 4296292 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk310 : scan (hit4) (downCost.drop 19) 1 40742848 23828245 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk311 : scan (hit4) (downCost.drop 18) 2 60274801 4296292 = false := by
  change scan (hit4) (19531953 :: downCost.drop 19) 2 60274801 4296292 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 19) 2 60274801 4296292
    (by decide) (by decide) down4Chunk309 down4Chunk310

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk312 : scan (hit4) (downCost.drop 18) 1 41042367 23528726 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk313 : scan (hit4) (downCost.drop 17) 2 60274801 4296292 = false := by
  change scan (hit4) (19232434 :: downCost.drop 18) 2 60274801 4296292 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 18) 2 60274801 4296292
    (by decide) (by decide) down4Chunk311 down4Chunk312

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk314 : scan (hit4) (downCost.drop 17) 1 41533820 23037273 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk315 : scan (hit4) (downCost.drop 16) 2 60274801 4296292 = false := by
  change scan (hit4) (18740981 :: downCost.drop 17) 2 60274801 4296292 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 17) 2 60274801 4296292
    (by decide) (by decide) down4Chunk313 down4Chunk314

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk316 : scan (hit4) (downCost.drop 16) 1 42079156 22491937 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk317 : scan (hit4) (downCost.drop 15) 2 60274801 4296292 = false := by
  change scan (hit4) (18195645 :: downCost.drop 16) 2 60274801 4296292 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 16) 2 60274801 4296292
    (by decide) (by decide) down4Chunk315 down4Chunk316

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk318 : scan (hit4) (downCost.drop 15) 1 42273562 22297531 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk319 : scan (hit4) (downCost.drop 14) 2 60274801 4296292 = false := by
  change scan (hit4) (18001239 :: downCost.drop 15) 2 60274801 4296292 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 15) 2 60274801 4296292
    (by decide) (by decide) down4Chunk317 down4Chunk318

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk320 : scan (hit4) (downCost.drop 14) 1 43346813 21224280 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk321 : scan (hit4) (downCost.drop 13) 2 60274801 4296292 = false := by
  change scan (hit4) (16927988 :: downCost.drop 14) 2 60274801 4296292 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 14) 2 60274801 4296292
    (by decide) (by decide) down4Chunk319 down4Chunk320

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk322 : scan (hit4) (downCost.drop 13) 1 43582749 20988344 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk323 : scan (hit4) (downCost.drop 12) 2 60274801 4296292 = false := by
  change scan (hit4) (16692052 :: downCost.drop 13) 2 60274801 4296292 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 13) 2 60274801 4296292
    (by decide) (by decide) down4Chunk321 down4Chunk322

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk324 : scan (hit4) (downCost.drop 12) 1 44077126 20493967 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk325 : scan (hit4) (downCost.drop 11) 2 60274801 4296292 = false := by
  change scan (hit4) (16197675 :: downCost.drop 12) 2 60274801 4296292 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 12) 2 60274801 4296292
    (by decide) (by decide) down4Chunk323 down4Chunk324

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk326 : scan (hit4) (downCost.drop 11) 1 44335879 20235214 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk327 : scan (hit4) (downCost.drop 10) 2 60274801 4296292 = false := by
  change scan (hit4) (15938922 :: downCost.drop 11) 2 60274801 4296292 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 11) 2 60274801 4296292
    (by decide) (by decide) down4Chunk325 down4Chunk326

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk328 : scan (hit4) (downCost.drop 10) 1 46060380 18510713 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk329 : scan (hit4) (downCost.drop 9) 2 60274801 4296292 = false := by
  change scan (hit4) (14214421 :: downCost.drop 10) 2 60274801 4296292 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 10) 2 60274801 4296292
    (by decide) (by decide) down4Chunk327 down4Chunk328

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk330 : scan (hit4) (downCost.drop 9) 1 48105605 16465488 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk331 : scan (hit4) (downCost.drop 8) 2 60274801 4296292 = false := by
  change scan (hit4) (12169196 :: downCost.drop 9) 2 60274801 4296292 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 9) 2 60274801 4296292
    (by decide) (by decide) down4Chunk329 down4Chunk330

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk332 : scan (hit4) (downCost.drop 8) 1 48865040 15706053 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk333 : scan (hit4) (downCost.drop 7) 2 60274801 4296292 = false := by
  change scan (hit4) (11409761 :: downCost.drop 8) 2 60274801 4296292 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 8) 2 60274801 4296292
    (by decide) (by decide) down4Chunk331 down4Chunk332

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk334 : scan (hit4) (downCost.drop 7) 1 49260126 15310967 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk335 : scan (hit4) (downCost.drop 6) 2 60274801 4296292 = false := by
  change scan (hit4) (11014675 :: downCost.drop 7) 2 60274801 4296292 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 7) 2 60274801 4296292
    (by decide) (by decide) down4Chunk333 down4Chunk334

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk336 : scan (hit4) (downCost.drop 6) 1 50081947 14489146 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk337 : scan (hit4) (downCost.drop 5) 2 60274801 4296292 = false := by
  change scan (hit4) (10192854 :: downCost.drop 6) 2 60274801 4296292 = false
  exact scan_reassemble (hit4) 10192854 (downCost.drop 6) 2 60274801 4296292
    (by decide) (by decide) down4Chunk335 down4Chunk336

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk338 : scan (hit4) (downCost.drop 5) 1 51396585 13174508 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk339 : scan (hit4) (downCost.drop 4) 2 60274801 4296292 = false := by
  change scan (hit4) (8878216 :: downCost.drop 5) 2 60274801 4296292 = false
  exact scan_reassemble (hit4) 8878216 (downCost.drop 5) 2 60274801 4296292
    (by decide) (by decide) down4Chunk337 down4Chunk338

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk340 : scan (hit4) (downCost.drop 4) 1 51857393 12713700 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk341 : scan (hit4) (downCost.drop 3) 2 60274801 4296292 = false := by
  change scan (hit4) (8417408 :: downCost.drop 4) 2 60274801 4296292 = false
  exact scan_reassemble (hit4) 8417408 (downCost.drop 4) 2 60274801 4296292
    (by decide) (by decide) down4Chunk339 down4Chunk340

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk342 : scan (hit4) (downCost.drop 3) 1 54339574 10231519 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk343 : scan (hit4) (downCost.drop 2) 2 60274801 4296292 = false := by
  change scan (hit4) (5935227 :: downCost.drop 3) 2 60274801 4296292 = false
  exact scan_reassemble (hit4) 5935227 (downCost.drop 3) 2 60274801 4296292
    (by decide) (by decide) down4Chunk341 down4Chunk342

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk344 : scan (hit4) (downCost.drop 1) 3 64571093 0 = false := by
  change scan (hit4) (4296292 :: downCost.drop 2) 3 64571093 0 = false
  exact scan_reassemble (hit4) 4296292 (downCost.drop 2) 3 64571093 0
    (by decide) (by decide) down4Chunk308 down4Chunk343

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk345 : scan (hit4) (downCost.drop 19) 2 62032635 2538458 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk346 : scan (hit4) (downCost.drop 19) 1 42500682 22070411 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk347 : scan (hit4) (downCost.drop 18) 2 62032635 2538458 = false := by
  change scan (hit4) (19531953 :: downCost.drop 19) 2 62032635 2538458 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 19) 2 62032635 2538458
    (by decide) (by decide) down4Chunk345 down4Chunk346

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk348 : scan (hit4) (downCost.drop 18) 1 42800201 21770892 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk349 : scan (hit4) (downCost.drop 17) 2 62032635 2538458 = false := by
  change scan (hit4) (19232434 :: downCost.drop 18) 2 62032635 2538458 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 18) 2 62032635 2538458
    (by decide) (by decide) down4Chunk347 down4Chunk348

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk350 : scan (hit4) (downCost.drop 17) 1 43291654 21279439 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk351 : scan (hit4) (downCost.drop 16) 2 62032635 2538458 = false := by
  change scan (hit4) (18740981 :: downCost.drop 17) 2 62032635 2538458 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 17) 2 62032635 2538458
    (by decide) (by decide) down4Chunk349 down4Chunk350

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk352 : scan (hit4) (downCost.drop 16) 1 43836990 20734103 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk353 : scan (hit4) (downCost.drop 15) 2 62032635 2538458 = false := by
  change scan (hit4) (18195645 :: downCost.drop 16) 2 62032635 2538458 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 16) 2 62032635 2538458
    (by decide) (by decide) down4Chunk351 down4Chunk352

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk354 : scan (hit4) (downCost.drop 15) 1 44031396 20539697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk355 : scan (hit4) (downCost.drop 14) 2 62032635 2538458 = false := by
  change scan (hit4) (18001239 :: downCost.drop 15) 2 62032635 2538458 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 15) 2 62032635 2538458
    (by decide) (by decide) down4Chunk353 down4Chunk354

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk356 : scan (hit4) (downCost.drop 14) 1 45104647 19466446 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk357 : scan (hit4) (downCost.drop 13) 2 62032635 2538458 = false := by
  change scan (hit4) (16927988 :: downCost.drop 14) 2 62032635 2538458 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 14) 2 62032635 2538458
    (by decide) (by decide) down4Chunk355 down4Chunk356

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk358 : scan (hit4) (downCost.drop 13) 1 45340583 19230510 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk359 : scan (hit4) (downCost.drop 12) 2 62032635 2538458 = false := by
  change scan (hit4) (16692052 :: downCost.drop 13) 2 62032635 2538458 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 13) 2 62032635 2538458
    (by decide) (by decide) down4Chunk357 down4Chunk358

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk360 : scan (hit4) (downCost.drop 12) 1 45834960 18736133 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk361 : scan (hit4) (downCost.drop 11) 2 62032635 2538458 = false := by
  change scan (hit4) (16197675 :: downCost.drop 12) 2 62032635 2538458 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 12) 2 62032635 2538458
    (by decide) (by decide) down4Chunk359 down4Chunk360

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk362 : scan (hit4) (downCost.drop 11) 1 46093713 18477380 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk363 : scan (hit4) (downCost.drop 10) 2 62032635 2538458 = false := by
  change scan (hit4) (15938922 :: downCost.drop 11) 2 62032635 2538458 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 11) 2 62032635 2538458
    (by decide) (by decide) down4Chunk361 down4Chunk362

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk364 : scan (hit4) (downCost.drop 10) 1 47818214 16752879 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk365 : scan (hit4) (downCost.drop 9) 2 62032635 2538458 = false := by
  change scan (hit4) (14214421 :: downCost.drop 10) 2 62032635 2538458 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 10) 2 62032635 2538458
    (by decide) (by decide) down4Chunk363 down4Chunk364

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk366 : scan (hit4) (downCost.drop 9) 1 49863439 14707654 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk367 : scan (hit4) (downCost.drop 8) 2 62032635 2538458 = false := by
  change scan (hit4) (12169196 :: downCost.drop 9) 2 62032635 2538458 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 9) 2 62032635 2538458
    (by decide) (by decide) down4Chunk365 down4Chunk366

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk368 : scan (hit4) (downCost.drop 8) 1 50622874 13948219 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk369 : scan (hit4) (downCost.drop 7) 2 62032635 2538458 = false := by
  change scan (hit4) (11409761 :: downCost.drop 8) 2 62032635 2538458 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 8) 2 62032635 2538458
    (by decide) (by decide) down4Chunk367 down4Chunk368

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk370 : scan (hit4) (downCost.drop 7) 1 51017960 13553133 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk371 : scan (hit4) (downCost.drop 6) 2 62032635 2538458 = false := by
  change scan (hit4) (11014675 :: downCost.drop 7) 2 62032635 2538458 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 7) 2 62032635 2538458
    (by decide) (by decide) down4Chunk369 down4Chunk370

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk372 : scan (hit4) (downCost.drop 6) 1 51839781 12731312 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk373 : scan (hit4) (downCost.drop 5) 2 62032635 2538458 = false := by
  change scan (hit4) (10192854 :: downCost.drop 6) 2 62032635 2538458 = false
  exact scan_reassemble (hit4) 10192854 (downCost.drop 6) 2 62032635 2538458
    (by decide) (by decide) down4Chunk371 down4Chunk372

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk374 : scan (hit4) (downCost.drop 5) 1 53154419 11416674 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk375 : scan (hit4) (downCost.drop 4) 2 62032635 2538458 = false := by
  change scan (hit4) (8878216 :: downCost.drop 5) 2 62032635 2538458 = false
  exact scan_reassemble (hit4) 8878216 (downCost.drop 5) 2 62032635 2538458
    (by decide) (by decide) down4Chunk373 down4Chunk374

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk376 : scan (hit4) (downCost.drop 4) 1 53615227 10955866 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk377 : scan (hit4) (downCost.drop 3) 2 62032635 2538458 = false := by
  change scan (hit4) (8417408 :: downCost.drop 4) 2 62032635 2538458 = false
  exact scan_reassemble (hit4) 8417408 (downCost.drop 4) 2 62032635 2538458
    (by decide) (by decide) down4Chunk375 down4Chunk376

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk378 : scan (hit4) (downCost.drop 3) 1 56097408 8473685 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk379 : scan (hit4) (downCost.drop 2) 2 62032635 2538458 = false := by
  change scan (hit4) (5935227 :: downCost.drop 3) 2 62032635 2538458 = false
  exact scan_reassemble (hit4) 5935227 (downCost.drop 3) 2 62032635 2538458
    (by decide) (by decide) down4Chunk377 down4Chunk378

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk380 : scan (hit4) (downCost.drop 2) 1 57736343 6834750 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk381 : scan (hit4) (downCost.drop 1) 2 62032635 2538458 = false := by
  change scan (hit4) (4296292 :: downCost.drop 2) 2 62032635 2538458 = false
  exact scan_reassemble (hit4) 4296292 (downCost.drop 2) 2 62032635 2538458
    (by decide) (by decide) down4Chunk379 down4Chunk380

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan (hit4) (downCost.drop 0) 3 64571093 0 = false := by
  change scan (hit4) (2538458 :: downCost.drop 1) 3 64571093 0 = false
  exact scan_reassemble (hit4) 2538458 (downCost.drop 1) 3 64571093 0
    (by decide) (by decide) down4Chunk344 down4Chunk381

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 239717577 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 239717577 82621742 3 4 12769977 18050649 downCost upCost queries hit4 downOrder upOrder qBound
  · exact floor ([2538458,4296292,5935227] : List ℕ).toFinset downCost.toFinset 3 5935227 12769977
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([2057329,3505246,4252781,8235293] : List ℕ).toFinset upCost.toFinset 4 8235293 18050649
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := SparseExchangePoints.answer
