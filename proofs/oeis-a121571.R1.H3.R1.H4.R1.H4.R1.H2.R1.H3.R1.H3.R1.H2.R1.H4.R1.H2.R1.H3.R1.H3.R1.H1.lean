import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1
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



private def downCost : List ℕ := [5935227,8417408,8878216,10192854,11014675,11409761,12169196,14214421,15938922,16197675,16692052,16927988,18001239,18195645,18740981,19232434,19531953,19941697,20307062,20419567,20917831,21005438,21246169,21389316,21793888,21885093,21927087,22004290,22039667,22104380,22211826,22275509,22310960,22354926,22367370,22389289,22415561,22422763,22440375,22452920,22459007,22461478,22465443,22469404,22470305,22472086,22472709,22472904,22473133,22473191,22473242]
private def upCost : List ℕ := [2057329,3505246,4252781,8235293,14538723,16505714,17518102,19601911,27541801,31268072,37936445,39341263,42224260,46736382,53114776,58180409,63496485,67183676,72935269,81029235,85264088,94122302,105950351,108419965,121306536,123993936,132282514,138000373,146872428,159268018,165714979,169002032,175705131,196873300,211898142,219693617,235866323,244249890,257205767,284527650,289268889,334452447,350551855,378586923,396149027,414281686,420454805,439367244,472225897,492764328,513935738,521135758,543171188,565869837,581377226,589244881,638077506,680956732,689777063,707666310,735129395,763360027,772943249,832296244,852799549,884243361,927477187,983672343,1030394197,1091062896,1141455514,1180357871,1220227359,1247352158,1302931448,1345798233,1374948134]
private def queries : List ℕ := [341276146,342458632,347021483]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem downOrder : downCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem upOrder : upCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem qBound : ∀ q ∈ queries, q ≤ 245896218+101125265 := by decide +kernel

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
private def hit4 (q : ℕ) : Bool := (if q < 28731436 then (if q < 20612836 then (if q < 17413608 then (if q < 15811560 then (if q < 15055814 then (if q < 14666770 then (if q < 14528814 then (if q < 14453850 then (if q < 14392128 then (if q < 14383695 then (q == 14359008) else (q == 14383695)) else (if q < 14398384 then (q == 14392128) else (if q < 14434872 then (q == 14398384) else (q == 14434872)))) else (if q < 14478188 then (if q < 14454428 then (q == 14453850) else (if q < 14477971 then (q == 14454428) else (q == 14477971))) else (if q < 14488116 then (q == 14478188) else (if q < 14526204 then (q == 14488116) else (q == 14526204))))) else (if q < 14623671 then (if q < 14548103 then (if q < 14529392 then (q == 14528814) else (q == 14529392)) else (if q < 14553793 then (q == 14548103) else (if q < 14558087 then (q == 14553793) else (q == 14558087)))) else (if q < 14647994 then (if q < 14626281 then (q == 14623671) else (if q < 14645384 then (q == 14626281) else (q == 14645384))) else (if q < 14654450 then (q == 14647994) else (if q < 14665871 then (q == 14654450) else (q == 14665871)))))) else (if q < 14869823 then (if q < 14776012 then (if q < 14725283 then (if q < 14698603 then (q == 14666770) else (q == 14698603)) else (if q < 14762253 then (q == 14725283) else (if q < 14763152 then (q == 14762253) else (q == 14763152)))) else (if q < 14812956 then (if q < 14791635 then (q == 14776012) else (if q < 14799172 then (q == 14791635) else (q == 14799172))) else (if q < 14833335 then (q == 14812956) else (if q < 14845224 then (q == 14833335) else (q == 14845224))))) else (if q < 14906113 then (if q < 14888524 then (if q < 14879071 then (q == 14869823) else (q == 14879071)) else (if q < 14902769 then (q == 14888524) else (if q < 14905214 then (q == 14902769) else (q == 14905214)))) else (if q < 14962042 then (if q < 14908723 then (q == 14906113) else (if q < 14910815 then (q == 14908723) else (q == 14910815))) else (if q < 14978525 then (q == 14962042) else (if q < 14990714 then (q == 14978525) else (q == 14990714))))))) else (if q < 15413406 then (if q < 15211541 then (if q < 15131230 then (if q < 15067556 then (if q < 15058424 then (q == 15055814) else (q == 15058424)) else (if q < 15106543 then (q == 15067556) else (if q < 15109153 then (q == 15106543) else (q == 15109153)))) else (if q < 15160812 then (if q < 15134132 then (q == 15131230) else (if q < 15144859 then (q == 15134132) else (q == 15144859))) else (if q < 15184374 then (q == 15160812) else (if q < 15201385 then (q == 15184374) else (q == 15201385))))) else (if q < 15321245 then (if q < 15276349 then (if q < 15238355 then (q == 15211541) else (q == 15238355)) else (if q < 15301328 then (q == 15276349) else (if q < 15312055 then (q == 15301328) else (q == 15312055)))) else (if q < 15362784 then (if q < 15324696 then (q == 15321245) else (if q < 15332030 then (q == 15324696) else (q == 15332030))) else (if q < 15394886 then (q == 15362784) else (if q < 15401985 then (q == 15394886) else (q == 15401985)))))) else (if q < 15580870 then (if q < 15541780 then (if q < 15466816 then (if q < 15450697 then (q == 15413406) else (q == 15450697)) else (if q < 15509788 then (q == 15466816) else (if q < 15539170 then (q == 15509788) else (q == 15539170)))) else (if q < 15560491 then (if q < 15546707 then (q == 15541780) else (if q < 15549317 then (q == 15546707) else (q == 15549317))) else (if q < 15566181 then (q == 15560491) else (if q < 15577486 then (q == 15566181) else (q == 15577486))))) else (if q < 15636914 then (if q < 15617358 then (if q < 15584918 then (q == 15580870) else (q == 15584918)) else (if q < 15626606 then (q == 15617358) else (if q < 15636059 then (q == 15626606) else (q == 15636059)))) else (if q < 15679158 then (if q < 15660457 then (q == 15636914) else (if q < 15678259 then (q == 15660457) else (q == 15678259))) else (if q < 15711878 then (q == 15679158) else (if q < 15746547 then (q == 15711878) else (q == 15746547)))))))) else (if q < 16649302 then (if q < 16173200 then (if q < 15995468 then (if q < 15918059 then (if q < 15882789 then (if q < 15848357 then (q == 15811560) else (q == 15848357)) else (if q < 15890123 then (q == 15882789) else (if q < 15892394 then (q == 15890123) else (q == 15892394)))) else (if q < 15974121 then (if q < 15920504 then (q == 15918059) else (if q < 15944739 then (q == 15920504) else (q == 15944739))) else (if q < 15981658 then (q == 15974121) else (if q < 15985890 then (q == 15981658) else (q == 15985890))))) else (if q < 16085255 then (if q < 16061557 then (if q < 16008790 then (q == 15995468) else (q == 16008790)) else (if q < 16070689 then (q == 16061557) else (if q < 16071588 then (q == 16070689) else (q == 16071588)))) else (if q < 16093301 then (if q < 16087700 then (q == 16085255) else (if q < 16089530 then (q == 16087700) else (q == 16089530))) else (if q < 16112286 then (q == 16093301) else (if q < 16146520 then (q == 16112286) else (q == 16146520)))))) else (if q < 16420841 then (if q < 16250042 then (if q < 16198232 then (if q < 16179391 then (q == 16173200) else (q == 16179391)) else (if q < 16223929 then (q == 16198232) else (if q < 16231466 then (q == 16223929) else (q == 16231466)))) else (if q < 16350686 then (if q < 16313716 then (q == 16250042) else (if q < 16325021 then (q == 16313716) else (q == 16325021))) else (if q < 16353131 then (q == 16350686) else (if q < 16366860 then (q == 16353131) else (q == 16366860))))) else (if q < 16553561 then (if q < 16428696 then (if q < 16425794 then (q == 16420841) else (q == 16425794)) else (if q < 16503731 then (q == 16428696) else (if q < 16525078 then (q == 16503731) else (q == 16525078)))) else (if q < 16561997 then (if q < 16554460 then (q == 16553561) else (if q < 16559095 then (q == 16554460) else (q == 16559095))) else (if q < 16595892 then (q == 16561997) else (if q < 16641896 then (q == 16595892) else (q == 16641896))))))) else (if q < 16957705 then (if q < 16759972 then (if q < 16724266 then (if q < 16668039 then (if q < 16665594 then (q == 16649302) else (q == 16665594)) else (if q < 16692274 then (q == 16668039) else (if q < 16721656 then (q == 16692274) else (q == 16721656)))) else (if q < 16743003 then (if q < 16729193 then (q == 16724266) else (if q < 16731803 then (q == 16729193) else (q == 16731803))) else (if q < 16756325 then (q == 16743003) else (if q < 16758935 then (q == 16756325) else (q == 16758935))))) else (if q < 16846062 then (if q < 16809092 then (if q < 16779947 then (q == 16759972) else (q == 16779947)) else (if q < 16810701 then (q == 16809092) else (if q < 16818224 then (q == 16810701) else (q == 16818224)))) else (if q < 16860745 then (if q < 16855515 then (q == 16846062) else (if q < 16859821 then (q == 16855515) else (q == 16859821))) else (if q < 16861323 then (q == 16860745) else (if q < 16929033 then (q == 16861323) else (q == 16929033)))))) else (if q < 17098221 then (if q < 17032835 then (if q < 16994046 then (if q < 16989023 then (q == 16957705) else (q == 16989023)) else (if q < 16994624 then (q == 16994046) else (if q < 17012566 then (q == 16994624) else (q == 17012566)))) else (if q < 17074523 then (if q < 17065275 then (q == 17032835) else (if q < 17072609 then (q == 17065275) else (q == 17072609))) else (if q < 17083077 then (q == 17074523) else (if q < 17083976 then (q == 17083077) else (q == 17083976))))) else (if q < 17191779 then (if q < 17151365 then (if q < 17100666 then (q == 17098221) else (q == 17100666)) else (if q < 17168376 then (q == 17151365) else (if q < 17191276 then (q == 17168376) else (q == 17191276)))) else (if q < 17338040 then (if q < 17253175 then (q == 17191779) else (if q < 17301096 then (q == 17253175) else (q == 17301096))) else (if q < 17340311 then (q == 17338040) else (if q < 17361877 then (q == 17340311) else (q == 17361877))))))))) else (if q < 18961037 then (if q < 18171509 then (if q < 17830612 then (if q < 17593597 then (if q < 17528211 then (if q < 17441084 then (if q < 17433807 then (q == 17413608) else (q == 17433807)) else (if q < 17507507 then (q == 17441084) else (if q < 17527482 then (q == 17507507) else (q == 17527482)))) else (if q < 17537447 then (if q < 17533172 then (q == 17528211) else (if q < 17535617 then (q == 17533172) else (q == 17535617))) else (if q < 17558236 then (q == 17537447) else (if q < 17574385 then (q == 17558236) else (q == 17574385))))) else (if q < 17668727 then (if q < 17608280 then (if q < 17603050 then (q == 17593597) else (q == 17603050)) else (if q < 17645250 then (q == 17608280) else (if q < 17646149 then (q == 17645250) else (q == 17646149)))) else (if q < 17762068 then (if q < 17736047 then (q == 17668727) else (if q < 17741581 then (q == 17736047) else (q == 17741581))) else (if q < 17778551 then (q == 17762068) else (if q < 17780370 then (q == 17778551) else (q == 17780370)))))) else (if q < 18007012 then (if q < 17938811 then (if q < 17855840 then (if q < 17833514 then (q == 17830612) else (q == 17833514)) else (if q < 17858450 then (q == 17855840) else (if q < 17873711 then (q == 17858450) else (q == 17873711)))) else (if q < 18000710 then (if q < 17941421 then (q == 17938811) else (if q < 17948269 then (q == 17941421) else (q == 17948269))) else (if q < 18001411 then (q == 18000710) else (if q < 18004313 then (q == 18001411) else (q == 18004313))))) else (if q < 18085575 then (if q < 18028548 then (if q < 18027856 then (q == 18007012) else (q == 18027856)) else (if q < 18043809 then (q == 18028548) else (if q < 18079277 then (q == 18043809) else (q == 18079277)))) else (if q < 18140191 then (if q < 18113511 then (q == 18085575) else (if q < 18115956 then (q == 18113511) else (q == 18115956))) else (if q < 18161143 then (q == 18140191) else (if q < 18163753 then (q == 18161143) else (q == 18163753))))))) else (if q < 18460700 then (if q < 18283152 then (if q < 18204242 then (if q < 18190920 then (if q < 18177110 then (q == 18171509) else (q == 18177110)) else (if q < 18195052 then (q == 18190920) else (if q < 18198457 then (q == 18195052) else (q == 18198457)))) else (if q < 18266141 then (if q < 18257009 then (q == 18204242) else (if q < 18265563 then (q == 18257009) else (q == 18265563))) else (if q < 18275746 then (q == 18266141) else (if q < 18280707 then (q == 18275746) else (q == 18280707))))) else (if q < 18374640 then (if q < 18307738 then (if q < 18284982 then (q == 18283152) else (q == 18284982)) else (if q < 18333851 then (q == 18307738) else (if q < 18374265 then (q == 18333851) else (q == 18374265)))) else (if q < 18417384 then (if q < 18380896 then (q == 18374640) else (if q < 18392785 then (q == 18380896) else (q == 18392785))) else (if q < 18436940 then (q == 18417384) else (if q < 18460483 then (q == 18436940) else (q == 18460483)))))) else (if q < 18681115 then (if q < 18540599 then (if q < 18509603 then (if q < 18483582 then (q == 18460700) else (q == 18483582)) else (if q < 18520526 then (q == 18509603) else (if q < 18526086 then (q == 18520526) else (q == 18526086)))) else (if q < 18608887 then (if q < 18596094 then (q == 18540599) else (if q < 18605985 then (q == 18596094) else (q == 18605985))) else (if q < 18616293 then (q == 18608887) else (if q < 18637370 then (q == 18616293) else (q == 18637370))))) else (if q < 18776083 then (if q < 18751848 then (if q < 18749013 then (q == 18681115) else (q == 18749013)) else (if q < 18756550 then (q == 18751848) else (if q < 18775391 then (q == 18756550) else (q == 18775391)))) else (if q < 18845902 then (if q < 18826812 then (q == 18776083) else (if q < 18827736 then (q == 18826812) else (q == 18827736))) else (if q < 18871130 then (q == 18845902) else (if q < 18944554 then (q == 18871130) else (q == 18944554)))))))) else (if q < 19692089 then (if q < 19288134 then (if q < 19116644 then (if q < 19041514 then (if q < 19016701 then (if q < 19013098 then (q == 18961037) else (q == 19013098)) else (if q < 19038326 then (q == 19016701) else (if q < 19040936 then (q == 19038326) else (q == 19040936)))) else (if q < 19056197 then (if q < 19050068 then (q == 19041514) else (if q < 19050967 then (q == 19050068) else (q == 19050967))) else (if q < 19089055 then (q == 19056197) else (if q < 19091665 then (q == 19089055) else (q == 19091665))))) else (if q < 19208018 then (if q < 19183897 then (if q < 19166886 then (q == 19116644) else (q == 19166886)) else (if q < 19184475 then (q == 19183897) else (if q < 19189498 then (q == 19184475) else (q == 19189498)))) else (if q < 19268061 then (if q < 19208235 then (q == 19208018) else (if q < 19210845 then (q == 19208235) else (q == 19210845))) else (if q < 19275588 then (q == 19268061) else (if q < 19278529 then (q == 19275588) else (q == 19278529)))))) else (if q < 19524893 then (if q < 19386728 then (if q < 19343629 then (if q < 19303757 then (q == 19288134) else (q == 19303757)) else (if q < 19346239 then (q == 19343629) else (if q < 19384905 then (q == 19346239) else (q == 19384905)))) else (if q < 19432674 then (if q < 19396186 then (q == 19386728) else (if q < 19408075 then (q == 19396186) else (q == 19408075))) else (if q < 19448627 then (q == 19432674) else (if q < 19449328 then (q == 19448627) else (q == 19449328))))) else (if q < 19609060 then (if q < 19563382 then (if q < 19541376 then (q == 19524893) else (q == 19541376)) else (if q < 19575271 then (q == 19563382) else (if q < 19599870 then (q == 19575271) else (q == 19599870)))) else (if q < 19621275 then (if q < 19618665 then (q == 19609060) else (if q < 19619426 then (q == 19618665) else (q == 19619426))) else (if q < 19642969 then (q == 19621275) else (if q < 19649758 then (q == 19642969) else (q == 19649758))))))) else (if q < 20053902 then (if q < 19864179 then (if q < 19768938 then (if q < 19723663 then (if q < 19708572 then (q == 19692089) else (q == 19708572)) else (if q < 19729059 then (q == 19723663) else (if q < 19764236 then (q == 19729059) else (q == 19764236)))) else (if q < 19819856 then (if q < 19788471 then (q == 19768938) else (if q < 19797603 then (q == 19788471) else (q == 19797603))) else (if q < 19839200 then (q == 19819856) else (if q < 19840702 then (q == 19839200) else (q == 19840702))))) else (if q < 19939036 then (if q < 19874906 then (if q < 19865301 then (q == 19864179) else (q == 19865301)) else (if q < 19914421 then (q == 19874906) else (if q < 19931499 then (q == 19914421) else (q == 19931499)))) else (if q < 19968402 then (if q < 19957520 then (q == 19939036) else (if q < 19957737 then (q == 19957520) else (q == 19957737))) else (if q < 19974003 then (q == 19968402) else (if q < 20051292 then (q == 19974003) else (q == 20051292)))))) else (if q < 20366961 then (if q < 20199765 then (if q < 20143721 then (if q < 20129032 then (q == 20053902) else (q == 20129032)) else (if q < 20180209 then (q == 20143721) else (if q < 20196863 then (q == 20180209) else (q == 20196863)))) else (if q < 20232554 then (if q < 20223308 then (q == 20199765) else (if q < 20224000 then (q == 20223308) else (q == 20224000))) else (if q < 20274729 then (q == 20232554) else (if q < 20349372 then (q == 20274729) else (q == 20349372))))) else (if q < 20476594 then (if q < 20411208 then (if q < 20390504 then (q == 20366961) else (if q < 20397293 then (q == 20390504) else (q == 20397293))) else (if q < 20458074 then (q == 20411208) else (if q < 20461015 then (q == 20458074) else (q == 20461015)))) else (if q < 20536972 then (if q < 20486243 then (q == 20476594) else (if q < 20507590 then (q == 20486243) else (q == 20507590))) else (if q < 20544509 then (q == 20536972) else (if q < 20567391 then (q == 20544509) else (q == 20567391)))))))))) else (if q < 24382707 then (if q < 22544824 then (if q < 21416319 then (if q < 21066582 then (if q < 20832244 then (if q < 20656152 then (if q < 20631814 then (if q < 20624408 then (q == 20612836) else (q == 20624408)) else (if q < 20648106 then (q == 20631814) else (if q < 20650551 then (q == 20648106) else (q == 20650551)))) else (if q < 20741447 then (if q < 20736051 then (q == 20656152) else (if q < 20738837 then (q == 20736051) else (q == 20738837))) else (if q < 20791546 then (q == 20741447) else (if q < 20812893 then (q == 20791546) else (q == 20812893))))) else (if q < 20951424 then (if q < 20876567 then (if q < 20832822 then (q == 20832244) else (q == 20832822)) else (if q < 20911545 then (q == 20876567) else (if q < 20929711 then (q == 20911545) else (q == 20929711)))) else (if q < 21023188 then (if q < 20980089 then (q == 20951424) else (if q < 20983692 then (q == 20980089) else (q == 20983692))) else (if q < 21047787 then (q == 21023188) else (if q < 21065683 then (q == 21047787) else (q == 21065683)))))) else (if q < 21245520 then (if q < 21156489 then (if q < 21133877 then (if q < 21096907 then (q == 21066582) else (q == 21096907)) else (if q < 21140006 then (q == 21133877) else (if q < 21150888 then (q == 21140006) else (q == 21150888)))) else (if q < 21212153 then (if q < 21158743 then (q == 21156489) else (if q < 21206199 then (q == 21158743) else (q == 21206199))) else (if q < 21233778 then (q == 21212153) else (if q < 21236388 then (q == 21233778) else (q == 21236388))))) else (if q < 21292044 then (if q < 21283608 then (if q < 21255125 then (q == 21245520) else (q == 21255125)) else (if q < 21284507 then (q == 21283608) else (if q < 21287117 then (q == 21284507) else (q == 21287117)))) else (if q < 21362338 then (if q < 21294654 then (q == 21292044) else (if q < 21322823 then (q == 21294654) else (q == 21322823))) else (if q < 21371943 then (q == 21362338) else (if q < 21379349 then (q == 21371943) else (q == 21379349))))))) else (if q < 21924728 then (if q < 21735929 then (if q < 21579779 then (if q < 21488982 then (if q < 21423596 then (q == 21416319) else (q == 21423596)) else (if q < 21491884 then (q == 21488982) else (if q < 21556897 then (q == 21491884) else (q == 21556897)))) else (if q < 21635460 then (if q < 21616749 then (q == 21579779) else (if q < 21628126 then (q == 21616749) else (q == 21628126))) else (if q < 21659080 then (q == 21635460) else (if q < 21731227 then (q == 21659080) else (q == 21731227))))) else (if q < 21845210 then (if q < 21795322 then (if q < 21754127 then (q == 21735929) else (q == 21754127)) else (if q < 21813218 then (q == 21795322) else (if q < 21816026 then (q == 21813218) else (q == 21816026)))) else (if q < 21921323 then (if q < 21852747 then (q == 21845210) else (if q < 21881412 then (q == 21852747) else (q == 21881412))) else (if q < 21923933 then (q == 21921323) else (if q < 21924511 then (q == 21923933) else (q == 21924511)))))) else (if q < 22248169 then (if q < 22098468 then (if q < 22068087 then (if q < 22015308 then (q == 21924728) else (q == 22015308)) else (if q < 22070358 then (q == 22068087) else (if q < 22096023 then (q == 22070358) else (q == 22096023)))) else (if q < 22163854 then (if q < 22143655 then (q == 22098468) else (if q < 22146265 then (q == 22143655) else (q == 22146265))) else (if q < 22171131 then (q == 22163854) else (if q < 22186754 then (q == 22171131) else (q == 22186754))))) else (if q < 22388685 then (if q < 22304432 then (if q < 22298898 then (q == 22248169) else (q == 22298898)) else (if q < 22316363 then (q == 22304432) else (if q < 22364284 then (q == 22316363) else (q == 22364284)))) else (if q < 22482821 then (if q < 22428006 then (q == 22388685) else (if q < 22466094 then (q == 22428006) else (q == 22466094))) else (if q < 22501662 then (q == 22482821) else (if q < 22504272 then (q == 22501662) else (q == 22504272)))))))) else (if q < 23401651 then (if q < 22936899 then (if q < 22739961 then (if q < 22654116 then (if q < 22591399 then (if q < 22563561 then (q == 22544824) else (q == 22563561)) else (if q < 22598805 then (q == 22591399) else (if q < 22606660 then (q == 22598805) else (q == 22606660)))) else (if q < 22731525 then (if q < 22671468 then (q == 22654116) else (if q < 22703042 then (q == 22671468) else (q == 22703042))) else (if q < 22734360 then (q == 22731525) else (if q < 22739062 then (q == 22734360) else (q == 22739062))))) else (if q < 22843558 then (if q < 22799235 then (if q < 22757903 then (q == 22739961) else (q == 22757903)) else (if q < 22819860 then (q == 22799235) else (if q < 22828414 then (q == 22819860) else (q == 22828414)))) else (if q < 22896702 then (if q < 22846003 then (q == 22843558) else (if q < 22893800 then (q == 22846003) else (q == 22893800))) else (if q < 22918415 then (q == 22896702) else (if q < 22934289 then (q == 22918415) else (q == 22934289)))))) else (if q < 23179144 then (if q < 23046433 then (if q < 22995704 then (if q < 22937116 then (q == 22936899) else (q == 22937116)) else (if q < 23027696 then (q == 22995704) else (if q < 23035233 then (q == 23027696) else (q == 23035233)))) else (if q < 23106997 then (if q < 23063898 then (q == 23046433) else (if q < 23083377 then (q == 23063898) else (q == 23083377))) else (if q < 23149492 then (q == 23106997) else (if q < 23158945 then (q == 23149492) else (q == 23158945))))) else (if q < 23329329 then (if q < 23261135 then (if q < 23250573 then (q == 23179144) else (q == 23250573)) else (if q < 23326141 then (q == 23261135) else (if q < 23328751 then (q == 23326141) else (q == 23328751)))) else (if q < 23367417 then (if q < 23338934 then (q == 23329329) else (if q < 23346340 then (q == 23338934) else (q == 23346340))) else (if q < 23369240 then (q == 23367417) else (if q < 23390587 then (q == 23369240) else (q == 23390587))))))) else (if q < 23909090 then (if q < 23619048 then (if q < 23523888 then (if q < 23486597 then (if q < 23479060 then (q == 23401651) else (q == 23479060)) else (if q < 23495209 then (q == 23486597) else (if q < 23507405 then (q == 23495209) else (q == 23507405)))) else (if q < 23591572 then (if q < 23546770 then (q == 23523888) else (if q < 23575949 then (q == 23546770) else (q == 23575949))) else (if q < 23601177 then (q == 23591572) else (if q < 23603787 then (q == 23601177) else (q == 23603787))))) else (if q < 23812201 then (if q < 23746748 then (if q < 23665307 then (q == 23619048) else (q == 23665307)) else (if q < 23751450 then (q == 23746748) else (if q < 23752349 then (q == 23751450) else (q == 23752349)))) else (if q < 23836602 then (if q < 23819738 then (q == 23812201) else (if q < 23830912 then (q == 23819738) else (q == 23830912))) else (if q < 23897027 then (q == 23836602) else (if q < 23906480 then (q == 23897027) else (q == 23906480)))))) else (if q < 24138122 then (if q < 24011478 then (if q < 23921548 then (if q < 23914011 then (q == 23909090) else (q == 23914011)) else (if q < 23948680 then (q == 23921548) else (if q < 23949579 then (q == 23948680) else (q == 23949579)))) else (if q < 24116775 then (if q < 24076286 then (q == 24011478) else (if q < 24081981 then (q == 24076286) else (q == 24081981))) else (if q < 24119385 then (q == 24116775) else (if q < 24126233 then (q == 24119385) else (q == 24126233))))) else (if q < 24271423 then (if q < 24182277 then (if q < 24161880 then (q == 24138122) else (if q < 24162721 then (q == 24161880) else (q == 24162721))) else (if q < 24205820 then (q == 24182277) else (if q < 24254940 then (q == 24205820) else (q == 24254940)))) else (if q < 24341717 then (if q < 24331978 then (q == 24271423) else (if q < 24339107 then (q == 24331978) else (q == 24339107))) else (if q < 24351322 then (q == 24341717) else (if q < 24379805 then (q == 24351322) else (q == 24379805))))))))) else (if q < 26582794 then (if q < 25542940 then (if q < 24934514 then (if q < 24696215 then (if q < 24511815 then (if q < 24494350 then (if q < 24443621 then (q == 24382707) else (q == 24443621)) else (if q < 24498985 then (q == 24494350) else (if q < 24501887 then (q == 24498985) else (q == 24501887)))) else (if q < 24661546 then (if q < 24549903 then (q == 24511815) else (if q < 24584137 then (q == 24549903) else (q == 24584137))) else (if q < 24669083 then (q == 24661546) else (if q < 24677695 then (q == 24669083) else (q == 24677695))))) else (if q < 24829516 then (if q < 24786851 then (if q < 24774058 then (q == 24696215) else (q == 24774058)) else (if q < 24795405 then (q == 24786851) else (if q < 24815334 then (q == 24795405) else (q == 24815334)))) else (if q < 24912223 then (if q < 24832126 then (q == 24829516) else (if q < 24909415 then (q == 24832126) else (q == 24909415))) else (if q < 24929812 then (q == 24912223) else (if q < 24933936 then (q == 24929812) else (q == 24933936)))))) else (if q < 25264467 then (if q < 25023866 then (if q < 24994687 then (if q < 24953355 then (q == 24934514) else (q == 24953355)) else (if q < 25002224 then (q == 24994687) else (if q < 25020925 then (q == 25002224) else (q == 25020925)))) else (if q < 25130242 then (if q < 25049094 then (q == 25023866) else (if q < 25079513 then (q == 25049094) else (q == 25079513))) else (if q < 25131166 then (q == 25130242) else (if q < 25194665 then (q == 25131166) else (q == 25194665))))) else (if q < 25395095 then (if q < 25344944 then (if q < 25344366 then (q == 25264467) else (q == 25344366)) else (if q < 25353498 then (q == 25344944) else (if q < 25354397 then (q == 25353498) else (q == 25354397)))) else (if q < 25514275 then (if q < 25462200 then (q == 25395095) else (if q < 25474396 then (q == 25462200) else (q == 25474396))) else (if q < 25521593 then (q == 25514275) else (if q < 25524203 then (q == 25521593) else (q == 25524203))))))) else (if q < 26014612 then (if q < 25719340 then (if q < 25610638 then (if q < 25562869 then (if q < 25562291 then (q == 25542940) else (q == 25562291)) else (if q < 25579018 then (q == 25562869) else (if q < 25586039 then (q == 25579018) else (q == 25586039)))) else (if q < 25702857 then (if q < 25659758 then (q == 25610638) else (if q < 25681471 then (q == 25659758) else (q == 25681471))) else (if q < 25713739 then (q == 25702857) else (if q < 25718441 then (q == 25713739) else (q == 25718441))))) else (if q < 25835259 then (if q < 25796629 then (if q < 25795730 then (q == 25719340) else (q == 25795730)) else (if q < 25799239 then (q == 25796629) else (if q < 25827722 then (q == 25799239) else (q == 25827722)))) else (if q < 25946902 then (if q < 25878701 then (q == 25835259) else (if q < 25942200 then (q == 25878701) else (q == 25942200))) else (if q < 25997820 then (q == 25946902) else (if q < 26012002 then (q == 25997820) else (q == 26012002)))))) else (if q < 26346796 then (if q < 26128871 then (if q < 26091901 then (if q < 26032489 then (q == 26014612) else (q == 26032489)) else (if q < 26101033 then (q == 26091901) else (if q < 26117000 then (q == 26101033) else (q == 26117000)))) else (if q < 26221931 then (if q < 26142630 then (q == 26128871) else (if q < 26144132 then (q == 26142630) else (q == 26144132))) else (if q < 26271832 then (q == 26221931) else (if q < 26277433 then (q == 26271832) else (q == 26277433))))) else (if q < 26484174 then (if q < 26358173 then (if q < 26357332 then (q == 26346796) else (q == 26357332)) else (if q < 26465333 then (q == 26358173) else (if q < 26465976 then (q == 26465333) else (q == 26465976)))) else (if q < 26535984 then (if q < 26486784 then (q == 26484174) else (if q < 26527430 then (q == 26486784) else (q == 26527430))) else (if q < 26575257 then (q == 26535984) else (if q < 26578159 then (q == 26575257) else (q == 26578159)))))))) else (if q < 27669848 then (if q < 27234319 then (if q < 26990857 then (if q < 26811020 then (if q < 26745355 then (if q < 26644686 then (q == 26582794) else (q == 26644686)) else (if q < 26761504 then (q == 26745355) else (if q < 26780024 then (q == 26761504) else (q == 26780024)))) else (if q < 26900927 then (if q < 26876406 then (q == 26811020) else (if q < 26879214 then (q == 26876406) else (q == 26879214))) else (if q < 26951536 then (q == 26900927) else (if q < 26978216 then (q == 26951536) else (q == 26978216))))) else (if q < 27107675 then (if q < 27017745 then (if q < 27010208 then (q == 26990857) else (q == 27010208)) else (if q < 27028945 then (q == 27017745) else (if q < 27044877 then (q == 27028945) else (q == 27044877)))) else (if q < 27212868 then (if q < 27129388 then (q == 27107675) else (if q < 27161656 then (q == 27129388) else (q == 27161656))) else (if q < 27214975 then (q == 27212868) else (if q < 27215478 then (q == 27214975) else (q == 27215478)))))) else (if q < 27481266 then (if q < 27362086 then (if q < 27283519 then (if q < 27243647 then (q == 27234319) else (q == 27243647)) else (if q < 27311357 then (q == 27283519) else (if q < 27326618 then (q == 27311357) else (q == 27326618)))) else (if q < 27454318 then (if q < 27384163 then (q == 27362086) else (if q < 27437307 then (q == 27384163) else (q == 27437307))) else (if q < 27459919 then (q == 27454318) else (if q < 27477721 then (q == 27459919) else (q == 27477721))))) else (if q < 27558555 then (if q < 27539818 then (if q < 27529282 then (q == 27481266) else (q == 27529282)) else (if q < 27546009 then (q == 27539818) else (if q < 27548950 then (q == 27546009) else (q == 27548950)))) else (if q < 27626749 then (if q < 27590547 then (q == 27558555) else (if q < 27598084 then (q == 27590547) else (q == 27598084))) else (if q < 27647819 then (q == 27626749) else (if q < 27648462 then (q == 27647819) else (q == 27648462))))))) else (if q < 28227941 then (if q < 27909191 then (if q < 27794713 then (if q < 27757743 then (if q < 27719749 then (q == 27669848) else (q == 27719749)) else (if q < 27765280 then (q == 27757743) else (if q < 27792412 then (q == 27765280) else (q == 27792412)))) else (if q < 27879539 then (if q < 27802250 then (q == 27794713) else (if q < 27813424 then (q == 27802250) else (q == 27813424))) else (if q < 27888992 then (q == 27879539) else (if q < 27891602 then (q == 27888992) else (q == 27891602))))) else (if q < 28030711 then (if q < 27932091 then (if q < 27913893 then (q == 27909191) else (q == 27913893)) else (if q < 27962510 then (q == 27932091) else (if q < 27991182 then (q == 27962510) else (q == 27991182)))) else (if q < 28184842 then (if q < 28058892 then (q == 28030711) else (if q < 28109621 then (q == 28058892) else (q == 28109621))) else (if q < 28225256 then (q == 28184842) else (if q < 28227363 then (q == 28225256) else (q == 28227363)))))) else (if q < 28542248 then (if q < 28399453 then (if q < 28324323 then (if q < 28228158 then (q == 28227941) else (q == 28228158)) else (if q < 28395354 then (q == 28324323) else (if q < 28397964 then (q == 28395354) else (q == 28397964)))) else (if q < 28467284 then (if q < 28426133 then (q == 28399453) else (if q < 28449695 then (q == 28426133) else (q == 28449695))) else (if q < 28476862 then (q == 28467284) else (if q < 28484399 then (q == 28476862) else (q == 28484399))))) else (if q < 28660207 then (if q < 28566649 then (if q < 28549785 then (q == 28542248) else (if q < 28558397 then (q == 28549785) else (q == 28558397))) else (if q < 28619793 then (q == 28566649) else (if q < 28639137 then (q == 28619793) else (q == 28639137)))) else (if q < 28679626 then (if q < 28660785 then (q == 28660207) else (if q < 28678727 then (q == 28660785) else (q == 28678727))) else (if q < 28682236 then (q == 28679626) else (if q < 28728495 then (q == 28682236) else (q == 28728495))))))))))) else (if q < 40027403 then (if q < 33540050 then (if q < 31090281 then (if q < 29759403 then (if q < 29240546 then (if q < 29062025 then (if q < 28902235 then (if q < 28814638 then (if q < 28812028 then (q == 28731436) else (q == 28812028)) else (if q < 28891927 then (q == 28814638) else (if q < 28894829 then (q == 28891927) else (q == 28894829)))) else (if q < 28984736 then (if q < 28974898 then (q == 28902235) else (if q < 28977199 then (q == 28974898) else (q == 28977199))) else (if q < 29006472 then (q == 28984736) else (if q < 29011868 then (q == 29006472) else (q == 29011868))))) else (if q < 29173668 then (if q < 29096379 then (if q < 29074666 then (q == 29062025) else (q == 29074666)) else (if q < 29112754 then (q == 29096379) else (if q < 29146988 then (q == 29112754) else (q == 29146988)))) else (if q < 29224397 then (if q < 29197230 then (q == 29173668) else (if q < 29213197 then (q == 29197230) else (q == 29213197))) else (if q < 29231934 then (q == 29224397) else (if q < 29240329 then (q == 29231934) else (q == 29240329)))))) else (if q < 29562173 then (if q < 29410427 then (if q < 29336909 then (if q < 29327456 then (q == 29240546) else (q == 29327456)) else (if q < 29367328 then (q == 29336909) else (if q < 29407742 then (q == 29367328) else (q == 29407742)))) else (if q < 29506809 then (if q < 29444712 then (q == 29410427) else (if q < 29496787 then (q == 29444712) else (q == 29496787))) else (if q < 29557538 then (q == 29506809) else (if q < 29561530 then (q == 29557538) else (q == 29561530))))) else (if q < 29649770 then (if q < 29632181 then (if q < 29565075 then (q == 29562173) else (q == 29565075)) else (if q < 29632759 then (q == 29632181) else (if q < 29642364 then (q == 29632759) else (q == 29642364)))) else (if q < 29724734 then (if q < 29673173 then (q == 29649770) else (if q < 29694017 then (q == 29673173) else (q == 29694017))) else (if q < 29732271 then (q == 29724734) else (if q < 29740883 then (q == 29732271) else (q == 29740883))))))) else (if q < 30416686 then (if q < 30084444 then (if q < 29994514 then (if q < 29843271 then (if q < 29827318 then (q == 29759403) else (q == 29827318)) else (if q < 29861213 then (q == 29843271) else (if q < 29907217 then (q == 29861213) else (q == 29907217)))) else (if q < 30074413 then (if q < 29997124 then (q == 29994514) else (if q < 29997702 then (q == 29997124) else (q == 29997702))) else (if q < 30074991 then (q == 30074413) else (if q < 30083545 then (q == 30074991) else (q == 30083545))))) else (if q < 30194354 then (if q < 30125142 then (if q < 30087054 then (q == 30084444) else (q == 30087054)) else (if q < 30126644 then (q == 30125142) else (if q < 30192247 then (q == 30126644) else (q == 30192247)))) else (if q < 30309065 then (if q < 30244322 then (q == 30194354) else (if q < 30259945 then (q == 30244322) else (q == 30259945))) else (if q < 30339844 then (q == 30309065) else (if q < 30379716 then (q == 30339844) else (q == 30379716)))))) else (if q < 30744016 then (if q < 30574853 then (if q < 30441552 then (if q < 30422815 then (q == 30416686) else (q == 30422815)) else (if q < 30509942 then (q == 30441552) else (if q < 30560671 then (q == 30509942) else (q == 30560671)))) else (if q < 30645147 then (if q < 30577463 then (q == 30574853) else (if q < 30627198 then (q == 30577463) else (q == 30627198))) else (if q < 30654752 then (q == 30645147) else (if q < 30679851 then (q == 30654752) else (q == 30679851))))) else (if q < 30858918 then (if q < 30762536 then (if q < 30744659 then (q == 30744016) else (q == 30744659)) else (if q < 30815245 then (q == 30762536) else (if q < 30855659 then (q == 30815245) else (q == 30855659)))) else (if q < 31007480 then (if q < 30874179 then (q == 30858918) else (if q < 30941889 then (q == 30874179) else (q == 30941889))) else (if q < 31010090 then (q == 31007480) else (if q < 31087379 then (q == 31010090) else (q == 31087379)))))))) else (if q < 32211313 then (if q < 31640164 then (if q < 31374733 then (if q < 31207537 then (if q < 31164221 then (if q < 31098835 then (q == 31090281) else (q == 31098835)) else (if q < 31180188 then (q == 31164221) else (if q < 31207320 then (q == 31180188) else (q == 31207320)))) else (if q < 31308206 then (if q < 31257477 then (q == 31207537) else (if q < 31266031 then (q == 31257477) else (q == 31266031))) else (if q < 31309130 then (q == 31308206) else (if q < 31324355 then (q == 31309130) else (q == 31324355))))) else (if q < 31528521 then (if q < 31463778 then (if q < 31442431 then (q == 31374733) else (q == 31442431)) else (if q < 31491551 then (q == 31463778) else (if q < 31522330 then (q == 31491551) else (q == 31522330)))) else (if q < 31573059 then (if q < 31531462 then (q == 31528521) else (if q < 31541067 then (q == 31531462) else (q == 31541067))) else (if q < 31580596 then (q == 31573059) else (if q < 31599172 then (q == 31580596) else (q == 31599172)))))) else (if q < 32021871 then (if q < 31827633 then (if q < 31756982 then (if q < 31692239 then (q == 31640164) else (q == 31692239)) else (if q < 31774924 then (q == 31756982) else (if q < 31777826 then (q == 31774924) else (q == 31777826)))) else (if q < 31889469 then (if q < 31846370 then (q == 31827633) else (if q < 31874208 then (q == 31846370) else (q == 31874208))) else (if q < 31945022 then (q == 31889469) else (if q < 32017169 then (q == 31945022) else (q == 32017169))))) else (if q < 32102669 then (if q < 32041404 then (if q < 32022770 then (q == 32021871) else (q == 32022770)) else (if q < 32056665 then (q == 32041404) else (if q < 32092133 then (q == 32056665) else (q == 32092133)))) else (if q < 32192576 then (if q < 32167354 then (q == 32102669) else (if q < 32189966 then (q == 32167354) else (q == 32189966))) else (if q < 32210453 then (q == 32192576) else (if q < 32210670 then (q == 32210453) else (q == 32210670))))))) else (if q < 32957988 then (if q < 32540909 then (if q < 32320594 then (if q < 32276056 then (if q < 32269865 then (q == 32211313) else (q == 32269865)) else (if q < 32278997 then (q == 32276056) else (if q < 32306835 then (q == 32278997) else (q == 32306835)))) else (if q < 32389806 then (if q < 32328131 then (q == 32320594) else (if q < 32346707 then (q == 32328131) else (q == 32346707))) else (if q < 32449796 then (q == 32389806) else (if q < 32525361 then (q == 32449796) else (q == 32525361))))) else (if q < 32713948 then (if q < 32621743 then (if q < 32612138 then (q == 32540909) else (q == 32612138)) else (if q < 32650226 then (q == 32621743) else (if q < 32711007 then (q == 32650226) else (q == 32711007)))) else (if q < 32822650 then (if q < 32769406 then (q == 32713948) else (if q < 32790214 then (q == 32769406) else (q == 32790214))) else (if q < 32939468 then (q == 32822650) else (if q < 32957410 then (q == 32939468) else (q == 32957410)))))) else (if q < 33288444 then (if q < 33129500 then (if q < 32960815 then (if q < 32958205 then (q == 32957988) else (q == 32958205)) else (if q < 32988984 then (q == 32960815) else (if q < 33054370 then (q == 32988984) else (q == 33054370)))) else (if q < 33204357 then (if q < 33179742 then (q == 33129500) else (if q < 33182644 then (q == 33179742) else (q == 33182644))) else (if q < 33222841 then (q == 33204357) else (if q < 33223058 then (q == 33222841) else (q == 33223058))))) else (if q < 33458542 then (if q < 33294287 then (if q < 33291346 then (q == 33288444) else (q == 33291346)) else (if q < 33349840 then (q == 33294287) else (if q < 33392939 then (q == 33349840) else (q == 33392939)))) else (if q < 33489321 then (if q < 33461483 then (q == 33458542) else (if q < 33465086 then (q == 33461483) else (q == 33465086))) else (if q < 33518908 then (q == 33489321) else (if q < 33537749 then (q == 33518908) else (q == 33537749))))))))) else (if q < 36498287 then (if q < 34853215 then (if q < 34195032 then (if q < 33794624 then (if q < 33659230 then (if q < 33615271 then (if q < 33547587 then (q == 33540050) else (q == 33547587)) else (if q < 33624876 then (q == 33615271) else (if q < 33632282 then (q == 33624876) else (q == 33632282)))) else (if q < 33736519 then (if q < 33723395 then (q == 33659230) else (if q < 33723973 then (q == 33723395) else (q == 33723973))) else (if q < 33741915 then (q == 33736519) else (if q < 33776048 then (q == 33741915) else (q == 33776048))))) else (if q < 33970593 then (if q < 33930179 then (if q < 33832712 then (q == 33794624) else (q == 33832712)) else (if q < 33951892 then (q == 33930179) else (if q < 33970376 then (q == 33951892) else (q == 33970376)))) else (if q < 34098143 then (if q < 33973278 then (q == 33970593) else (if q < 34069660 then (q == 33973278) else (q == 34069660))) else (if q < 34105680 then (q == 34098143) else (if q < 34140474 then (q == 34105680) else (q == 34140474)))))) else (if q < 34424064 then (if q < 34295122 then (if q < 34217323 then (if q < 34212621 then (q == 34195032) else (q == 34212621)) else (if q < 34236856 then (q == 34217323) else (if q < 34287585 then (q == 34236856) else (q == 34287585)))) else (if q < 34362806 then (if q < 34303734 then (q == 34295122) else (if q < 34362228 then (q == 34303734) else (q == 34362228))) else (if q < 34405327 then (q == 34362806) else (if q < 34406122 then (q == 34405327) else (q == 34406122))))) else (if q < 34637264 then (if q < 34557365 then (if q < 34470930 then (q == 34424064) else (q == 34470930)) else (if q < 34559975 then (q == 34557365) else (if q < 34627659 then (q == 34559975) else (q == 34627659)))) else (if q < 34757205 then (if q < 34701394 then (q == 34637264) else (if q < 34736361 then (q == 34701394) else (q == 34736361))) else (if q < 34797757 then (q == 34757205) else (if q < 34845678 then (q == 34797757) else (q == 34845678))))))) else (if q < 35743039 then (if q < 35280629 then (if q < 35072793 then (if q < 34924401 then (if q < 34906459 then (q == 34853215) else (q == 34906459)) else (if q < 34942567 then (q == 34924401) else (if q < 34985666 then (q == 34942567) else (q == 34985666)))) else (if q < 35152862 then (if q < 35118068 then (q == 35072793) else (if q < 35146733 then (q == 35118068) else (q == 35146733))) else (if q < 35189832 then (q == 35152862) else (if q < 35190049 then (q == 35189832) else (q == 35190049))))) else (if q < 35378096 then (if q < 35306867 then (if q < 35288166 then (q == 35280629) else (q == 35288166)) else (if q < 35307510 then (q == 35306867) else (if q < 35375194 then (q == 35307510) else (q == 35375194)))) else (if q < 35485899 then (if q < 35399809 then (q == 35378096) else (if q < 35418510 then (q == 35399809) else (q == 35418510))) else (if q < 35504740 then (q == 35485899) else (if q < 35545292 then (q == 35504740) else (q == 35545292)))))) else (if q < 36028164 then (if q < 35865603 then (if q < 35810145 then (if q < 35748142 then (q == 35743039) else (q == 35748142)) else (if q < 35820328 then (q == 35810145) else (if q < 35828882 then (q == 35820328) else (q == 35828882)))) else (if q < 35937367 then (if q < 35871981 then (q == 35865603) else (if q < 35918847 then (q == 35871981) else (q == 35918847))) else (if q < 35937584 then (q == 35937367) else (if q < 36005282 then (q == 35937584) else (q == 36005282))))) else (if q < 36300554 then (if q < 36054402 then (if q < 36035701 then (q == 36028164) else (q == 36035701)) else (if q < 36085181 then (q == 36054402) else (if q < 36162023 then (q == 36085181) else (q == 36162023)))) else (if q < 36372318 then (if q < 36301132 then (q == 36300554) else (if q < 36329219 then (q == 36301132) else (q == 36329219))) else (if q < 36390484 then (q == 36372318) else (if q < 36495677 then (q == 36390484) else (q == 36495677)))))))) else (if q < 38286246 then (if q < 37385501 then (if q < 36909558 then (if q < 36619516 then (if q < 36557680 then (if q < 36507873 then (q == 36498287) else (q == 36507873)) else (if q < 36594650 then (q == 36557680) else (if q < 36604255 then (q == 36594650) else (q == 36604255)))) else (if q < 36752817 then (if q < 36668385 then (q == 36619516) else (if q < 36751918 then (q == 36668385) else (q == 36751918))) else (if q < 36755427 then (q == 36752817) else (if q < 36832716 then (q == 36755427) else (q == 36832716))))) else (if q < 37119853 then (if q < 36952657 then (if q < 36930628 then (q == 36909558) else (q == 36930628)) else (if q < 37048089 then (q == 36952657) else (if q < 37085059 then (q == 37048089) else (q == 37085059)))) else (if q < 37276799 then (if q < 37162348 then (q == 37119853) else (if q < 37273858 then (q == 37162348) else (q == 37273858))) else (if q < 37313520 then (q == 37276799) else (if q < 37342185 then (q == 37313520) else (q == 37342185)))))) else (if q < 37912691 then (if q < 37678163 then (if q < 37501420 then (if q < 37483618 then (q == 37385501) else (q == 37483618)) else (if q < 37502319 then (q == 37501420) else (if q < 37520261 then (q == 37502319) else (q == 37520261)))) else (if q < 37777136 then (if q < 37680773 then (q == 37678163) else (if q < 37767208 then (q == 37680773) else (q == 37767208))) else (if q < 37831951 then (q == 37777136) else (if q < 37832594 then (q == 37831951) else (q == 37832594))))) else (if q < 38024334 then (if q < 37943594 then (if q < 37934404 then (q == 37912691) else (q == 37934404)) else (if q < 37955790 then (q == 37943594) else (if q < 38021393 then (q == 37955790) else (q == 38021393)))) else (if q < 38199835 then (if q < 38052172 then (q == 38024334) else (if q < 38195133 then (q == 38052172) else (q == 38195133))) else (if q < 38248955 then (q == 38199835) else (if q < 38267545 then (q == 38248955) else (q == 38267545))))))) else (if q < 39126080 then (if q < 38703325 then (if q < 38514743 then (if q < 38357475 then (if q < 38344834 then (q == 38286246) else (q == 38344834)) else (if q < 38395563 then (q == 38357475) else (if q < 38496006 then (q == 38395563) else (q == 38496006)))) else (if q < 38582096 then (if q < 38524671 then (q == 38514743) else (if q < 38579486 then (q == 38524671) else (q == 38579486))) else (if q < 38610265 then (q == 38582096) else (if q < 38683906 then (q == 38610265) else (q == 38683906))))) else (if q < 38925079 then (if q < 38828190 then (if q < 38799707 then (q == 38703325) else (q == 38799707)) else (if q < 38835727 then (q == 38828190) else (if q < 38844339 then (q == 38835727) else (q == 38844339)))) else (if q < 39014437 then (if q < 38947370 then (q == 38925079) else (if q < 38968178 then (q == 38947370) else (q == 38968178))) else (if q < 39015080 then (q == 39014437) else (if q < 39033781 then (q == 39015080) else (q == 39033781)))))) else (if q < 39696872 then (if q < 39382321 then (if q < 39280511 then (if q < 39264245 then (q == 39126080) else (q == 39264245)) else (if q < 39357800 then (q == 39280511) else (if q < 39360608 then (q == 39357800) else (q == 39360608)))) else (if q < 39469310 then (if q < 39431441 then (q == 39382321) else (if q < 39468411 then (q == 39431441) else (q == 39468411))) else (if q < 39487252 then (q == 39469310) else (if q < 39591874 then (q == 39487252) else (q == 39591874))))) else (if q < 39848115 then (if q < 39764582 then (if q < 39715713 then (q == 39696872) else (if q < 39761972 then (q == 39715713) else (q == 39761972))) else (if q < 39792751 then (q == 39764582) else (if q < 39843480 then (q == 39792751) else (q == 39843480)))) else (if q < 40010676 then (if q < 39851017 then (q == 39848115) else (if q < 39962660 then (q == 39851017) else (q == 39962660))) else (if q < 40018213 then (q == 40010676) else (if q < 40026825 then (q == 40018213) else (q == 40026825)))))))))) else (if q < 49615573 then (if q < 44009915 then (if q < 42043567 then (if q < 41031179 then (if q < 40540286 then (if q < 40283644 then (if q < 40108143 then (if q < 40045345 then (q == 40027403) else (q == 40045345)) else (if q < 40129856 then (q == 40108143) else (if q < 40215946 then (q == 40129856) else (q == 40215946)))) else (if q < 40478189 then (if q < 40372996 then (q == 40283644) else (if q < 40462997 then (q == 40372996) else (q == 40462997))) else (if q < 40480799 then (q == 40478189) else (if q < 40481698 then (q == 40480799) else (q == 40481698))))) else (if q < 40811330 then (if q < 40598552 then (if q < 40591015 then (q == 40540286) else (q == 40591015)) else (if q < 40650897 then (q == 40598552) else (if q < 40774360 then (q == 40650897) else (q == 40774360)))) else (if q < 40892070 then (if q < 40863405 then (q == 40811330) else (if q < 40879358 then (q == 40863405) else (q == 40879358))) else (if q < 40935169 then (q == 40892070) else (if q < 41030601 then (q == 40935169) else (q == 41030601)))))) else (if q < 41493262 then (if q < 41228334 then (if q < 41120531 then (if q < 41039791 then (q == 41031179) else (q == 41039791)) else (if q < 41209889 then (q == 41120531) else (if q < 41227831 then (q == 41209889) else (q == 41227831)))) else (if q < 41398432 then (if q < 41231236 then (q == 41228334) else (if q < 41296032 then (q == 41231236) else (q == 41296032))) else (if q < 41450163 then (q == 41398432) else (if q < 41466130 then (q == 41450163) else (q == 41466130))))) else (if q < 41663285 then (if q < 41558865 then (if q < 41493479 then (q == 41493262) else (q == 41493479)) else (if q < 41610940 then (q == 41558865) else (if q < 41660675 then (q == 41610940) else (q == 41660675)))) else (if q < 41815106 then (if q < 41663863 then (q == 41663285) else (if q < 41682704 then (q == 41663863) else (q == 41682704))) else (if q < 41926106 then (q == 41815106) else (if q < 41993816 then (q == 41926106) else (q == 41993816))))))) else (if q < 42997592 then (if q < 42561998 then (if q < 42241014 then (if q < 42213665 then (if q < 42046469 then (q == 42043567) else (q == 42046469)) else (if q < 42222277 then (q == 42213665) else (if q < 42240797 then (q == 42222277) else (q == 42240797)))) else (if q < 42410820 then (if q < 42243624 then (q == 42241014) else (if q < 42339987 then (q == 42243624) else (q == 42339987))) else (if q < 42478518 then (q == 42410820) else (if q < 42497255 then (q == 42478518) else (q == 42497255))))) else (if q < 42676251 then (if q < 42632649 then (if q < 42564608 then (q == 42561998) else (q == 42564608)) else (if q < 42673641 then (q == 42632649) else (if q < 42675748 then (q == 42673641) else (q == 42675748)))) else (if q < 42846349 then (if q < 42741351 then (q == 42676251) else (if q < 42830396 then (q == 42741351) else (q == 42830396))) else (if q < 42898080 then (q == 42846349) else (if q < 42907685 then (q == 42898080) else (q == 42907685)))))) else (if q < 43574386 then (if q < 43226053 then (if q < 43058857 then (if q < 43006782 then (q == 42997592) else (q == 43006782)) else (if q < 43087522 then (q == 43058857) else (if q < 43108592 then (q == 43087522) else (q == 43108592)))) else (if q < 43312143 then (if q < 43246757 then (q == 43226053) else (if q < 43263023 then (q == 43246757) else (q == 43263023))) else (if q < 43340312 then (q == 43312143) else (if q < 43423283 then (q == 43340312) else (q == 43423283))))) else (if q < 43744484 then (if q < 43577931 then (if q < 43577288 then (q == 43574386) else (q == 43577288)) else (if q < 43645615 then (q == 43577931) else (if q < 43688931 then (q == 43645615) else (q == 43688931)))) else (if q < 43858737 then (if q < 43747094 then (q == 43744484) else (if q < 43856127 then (q == 43747094) else (q == 43856127))) else (if q < 43945172 then (q == 43858737) else (if q < 43994292 then (q == 43945172) else (q == 43994292)))))))) else (if q < 46784229 then (if q < 45193044 then (if q < 44581064 then (if q < 44327433 then (if q < 44080566 then (if q < 44010558 then (q == 44009915) else (q == 44010558)) else (if q < 44189268 then (q == 44080566) else (if q < 44324823 then (q == 44189268) else (q == 44324823)))) else (if q < 44494629 then (if q < 44355602 then (q == 44327433) else (if q < 44445509 then (q == 44355602) else (q == 44445509))) else (if q < 44522798 then (q == 44494629) else (if q < 44573527 then (q == 44522798) else (q == 44573527))))) else (if q < 44760060 then (if q < 44692707 then (if q < 44589676 then (q == 44581064) else (q == 44589676)) else (if q < 44756872 then (q == 44692707) else (if q < 44757450 then (q == 44756872) else (q == 44757450)))) else (if q < 45025848 then (if q < 44828101 then (q == 44760060) else (if q < 45022303 then (q == 44828101) else (q == 45022303))) else (if q < 45103137 then (q == 45025848) else (if q < 45192401 then (q == 45103137) else (q == 45192401)))))) else (if q < 45942546 then (if q < 45593452 then (if q < 45337211 then (if q < 45213748 then (q == 45193044) else (q == 45213748)) else (if q < 45442209 then (q == 45337211) else (if q < 45541377 then (q == 45442209) else (q == 45541377)))) else (if q < 45772740 then (if q < 45769838 then (q == 45593452) else (if q < 45771841 then (q == 45769838) else (q == 45771841))) else (if q < 45790682 then (q == 45772740) else (if q < 45939936 then (q == 45790682) else (q == 45939936))))) else (if q < 46223526 then (if q < 46028981 then (if q < 45961283 then (q == 45942546) else (q == 45961283)) else (if q < 46204789 then (q == 46028981) else (if q < 46223309 then (q == 46204789) else (q == 46223309)))) else (if q < 46556667 then (if q < 46226136 then (q == 46223526) else (if q < 46519376 then (q == 46226136) else (q == 46519376))) else (if q < 46723863 then (q == 46556667) else (if q < 46776516 then (q == 46723863) else (q == 46776516))))))) else (if q < 48118536 then (if q < 47409200 then (if q < 46989294 then (if q < 46952324 then (if q < 46785128 then (q == 46784229) else (q == 46785128)) else (if q < 46954327 then (q == 46952324) else (if q < 46973671 then (q == 46954327) else (q == 46973671)))) else (if q < 47238599 then (if q < 47041369 then (q == 46989294) else (if q < 47195500 then (q == 47041369) else (q == 47195500))) else (if q < 47304202 then (q == 47238599) else (if q < 47405795 then (q == 47304202) else (q == 47405795))))) else (if q < 47701862 then (if q < 47560443 then (if q < 47531764 then (q == 47409200) else (q == 47531764)) else (if q < 47628127 then (q == 47560443) else (if q < 47671443 then (q == 47628127) else (q == 47671443)))) else (if q < 47966715 then (if q < 47736829 then (q == 47701862) else (if q < 47788904 then (q == 47736829) else (q == 47788904))) else (if q < 47967293 then (q == 47966715) else (if q < 47986134 then (q == 47967293) else (q == 47986134)))))) else (if q < 48868038 then (if q < 48421588 then (if q < 48307335 then (if q < 48171780 then (q == 48118536) else (q == 48171780)) else (if q < 48309945 then (q == 48307335) else (if q < 48418978 then (q == 48309945) else (q == 48418978)))) else (if q < 48751220 then (if q < 48643417 then (q == 48421588) else (if q < 48714250 then (q == 48643417) else (q == 48714250))) else (if q < 48752119 then (q == 48751220) else (if q < 48810613 then (q == 48752119) else (q == 48810613))))) else (if q < 49149779 then (if q < 49008360 then (if q < 48919315 then (q == 48868038) else (if q < 48979681 then (q == 48919315) else (q == 48979681))) else (if q < 49057480 then (q == 49008360) else (if q < 49085649 then (q == 49057480) else (q == 49085649)))) else (if q < 49390952 then (if q < 49301022 then (q == 49149779) else (if q < 49319723 then (q == 49301022) else (q == 49319723))) else (if q < 49498755 then (q == 49390952) else (if q < 49566453 then (q == 49498755) else (q == 49566453))))))))) else (if q < 57012993 then (if q < 53292724 then (if q < 51582564 then (if q < 50748939 then (if q < 50162167 then (if q < 49755895 then (if q < 49755252 then (q == 49615573) else (q == 49755252)) else (if q < 49933706 then (q == 49755895) else (if q < 50050524 then (q == 49933706) else (q == 50050524)))) else (if q < 50502787 then (if q < 50313988 then (q == 50162167) else (if q < 50501888 then (q == 50313988) else (q == 50501888))) else (if q < 50505397 then (q == 50502787) else (if q < 50681241 then (q == 50505397) else (q == 50681241))))) else (if q < 51063490 then (if q < 50798059 then (if q < 50767640 then (q == 50748939) else (q == 50767640)) else (if q < 50835029 then (q == 50798059) else (if q < 50946672 then (q == 50835029) else (q == 50946672)))) else (if q < 51514276 then (if q < 51286714 then (q == 51063490) else (if q < 51496474 then (q == 51286714) else (q == 51496474))) else (if q < 51515175 then (q == 51514276) else (if q < 51517178 then (q == 51515175) else (q == 51517178)))))) else (if q < 52594952 then (if q < 51968646 then (if q < 51844807 then (if q < 51684374 then (q == 51582564) else (q == 51684374)) else (if q < 51847417 then (q == 51844807) else (if q < 51949805 then (q == 51847417) else (q == 51949805)))) else (if q < 52245976 then (if q < 52017515 then (q == 51968646) else (if q < 52129158 then (q == 52017515) else (q == 52129158))) else (if q < 52264713 then (q == 52245976) else (if q < 52529566 then (q == 52264713) else (q == 52529566))))) else (if q < 52962193 then (if q < 52697340 then (if q < 52696762 then (q == 52594952) else (q == 52696762)) else (if q < 52734631 then (q == 52697340) else (if q < 52765050 then (q == 52734631) else (q == 52765050)))) else (if q < 53030481 then (if q < 53027293 then (q == 52962193) else (if q < 53029903 then (q == 53027293) else (q == 53029903))) else (if q < 53132291 then (q == 53030481) else (if q < 53277101 then (q == 53132291) else (q == 53277101))))))) else (if q < 54929184 then (if q < 54042869 then (if q < 53709728 then (if q < 53481267 then (if q < 53373464 then (q == 53292724) else (q == 53373464)) else (if q < 53482166 then (q == 53481267) else (if q < 53598085 then (q == 53482166) else (q == 53598085)))) else (if q < 53863873 then (if q < 53712630 then (q == 53709728) else (if q < 53777438 then (q == 53712630) else (q == 53777438))) else (if q < 53879826 then (q == 53863873) else (if q < 54040259 then (q == 53879826) else (q == 54040259))))) else (if q < 54496557 then (if q < 54212967 then (if q < 54144679 then (q == 54042869) else (q == 54144679)) else (if q < 54296500 then (q == 54212967) else (if q < 54475210 then (q == 54296500) else (q == 54475210)))) else (if q < 54725018 then (if q < 54613375 then (q == 54496557) else (if q < 54663753 then (q == 54613375) else (q == 54663753))) else (if q < 54780571 then (q == 54725018) else (if q < 54892214 then (q == 54780571) else (q == 54892214)))))) else (if q < 56059325 then (if q < 55311790 then (if q < 55222745 then (if q < 55046002 then (q == 54929184) else (q == 55046002)) else (if q < 55225355 then (q == 55222745) else (if q < 55244092 then (q == 55225355) else (q == 55244092)))) else (if q < 55565076 then (if q < 55360910 then (q == 55311790) else (if q < 55478986 then (q == 55360910) else (q == 55478986))) else (if q < 55676719 then (q == 55565076) else (if q < 55793537 then (q == 55676719) else (q == 55793537))))) else (if q < 56580366 then (if q < 56228488 then (if q < 56111670 then (q == 56059325) else (q == 56111670)) else (if q < 56247225 then (q == 56228488) else (if q < 56577464 then (q == 56247225) else (q == 56577464)))) else (if q < 56808827 then (if q < 56692009 then (q == 56580366) else (if q < 56747562 then (q == 56692009) else (q == 56747562))) else (if q < 56859205 then (q == 56808827) else (if q < 56976023 then (q == 56859205) else (q == 56976023)))))))) else (if q < 63505865 then (if q < 59455065 then (if q < 58340289 then (if q < 57695142 then (if q < 57327901 then (if q < 57259613 then (q == 57012993) else (q == 57259613)) else (if q < 57590144 then (q == 57327901) else (if q < 57592754 then (q == 57590144) else (q == 57592754)))) else (if q < 58022771 then (if q < 57759950 then (q == 57695142) else (if q < 57760528 then (q == 57759950) else (q == 57760528))) else (if q < 58025381 then (q == 58022771) else (if q < 58195479 then (q == 58025381) else (q == 58195479))))) else (if q < 58943014 then (if q < 58707530 then (if q < 58442677 then (q == 58340289) else (q == 58442677)) else (if q < 58772916 then (q == 58707530) else (if q < 58775818 then (q == 58772916) else (q == 58775818)))) else (if q < 59207867 then (if q < 59038061 then (q == 58943014) else (if q < 59205257 then (q == 59038061) else (q == 59205257))) else (if q < 59226604 then (q == 59207867) else (if q < 59343422 then (q == 59226604) else (q == 59343422)))))) else (if q < 61422056 then (if q < 60041837 then (if q < 59785596 then (if q < 59784697 then (q == 59455065) else (q == 59784697)) else (if q < 59788206 then (q == 59785596) else (if q < 59955402 then (q == 59788206) else (q == 59955402)))) else (if q < 60967183 then (if q < 60674521 then (q == 60041837) else (if q < 60791339 then (q == 60674521) else (q == 60791339))) else (if q < 61232614 then (q == 60967183) else (if q < 61310413 then (q == 61232614) else (q == 61310413))))) else (if q < 62415100 then (if q < 61868506 then (if q < 61538874 then (q == 61422056) else (q == 61538874)) else (if q < 61980149 then (q == 61868506) else (if q < 62322801 then (q == 61980149) else (q == 62322801)))) else (if q < 63050992 then (if q < 62758330 then (q == 62415100) else (if q < 62880894 then (q == 62758330) else (q == 62880894))) else (if q < 63162635 then (q == 63050992) else (if q < 63316423 then (q == 63162635) else (q == 63316423))))))) else (if q < 67725486 then (if q < 65511297 then (if q < 64328811 then (if q < 63770718 then (if q < 63768108 then (q == 63505865) else (q == 63768108)) else (if q < 64063380 then (q == 63770718) else (if q < 64063958 then (q == 64063380) else (q == 64063958)))) else (if q < 64847885 then (if q < 64498909 then (q == 64328811) else (if q < 64518253 then (q == 64498909) else (q == 64518253))) else (if q < 65076346 then (q == 64847885) else (if q < 65246444 then (q == 65076346) else (q == 65246444))))) else (if q < 66295802 then (if q < 65962661 then (if q < 65530034 then (q == 65511297) else (q == 65530034)) else (if q < 66030371 then (q == 65962661) else (if q < 66258832 then (q == 66030371) else (q == 66258832)))) else (if q < 67145147 then (if q < 66977951 then (q == 66295802) else (if q < 67043337 then (q == 66977951) else (q == 67043337))) else (if q < 67478288 then (q == 67145147) else (if q < 67613843 then (q == 67478288) else (q == 67613843)))))) else (if q < 70821683 then (if q < 69061760 then (if q < 68225823 then (if q < 68046470 then (q == 67725486) else (q == 68046470)) else (if q < 68626231 then (q == 68225823) else (if q < 69058858 then (q == 68626231) else (q == 69058858)))) else (if q < 70074148 then (if q < 69228956 then (q == 69061760) else (if q < 69809295 then (q == 69228956) else (q == 69809295))) else (if q < 70241344 then (q == 70074148) else (if q < 70593222 then (q == 70241344) else (q == 70593222))))) else (if q < 73791807 then (if q < 72041139 then (if q < 71025849 then (q == 70821683) else (if q < 71707998 then (q == 71025849) else (q == 71707998))) else (if q < 72208335 then (q == 72041139) else (if q < 72788674 then (q == 72208335) else (q == 72788674)))) else (if q < 77329279 then (if q < 74804195 then (q == 73791807) else (if q < 76771186 then (q == 74804195) else (q == 76771186))) else (if q < 78511765 then (q == 77329279) else (if q < 83074616 then (q == 78511765) else (q == 83074616))))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4Chunk0 : scan (rejectedDemand queries 245896218 14352635 hit4) (upCost.drop 1) 4 86772630 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4Chunk1 : scan (rejectedDemand queries 245896218 14352635 hit4) (upCost.drop 1) 3 84715301 2057329 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 245896218 14352635 hit4) (upCost.drop 0) 4 86772630 0 = false := by
  change scan (rejectedDemand queries 245896218 14352635 hit4) (2057329 :: upCost.drop 1) 4 86772630 0 = false
  exact scan_reassemble (rejectedDemand queries 245896218 14352635 hit4) 2057329 (upCost.drop 1) 4 86772630 0
    (by decide) (by decide) up4Chunk0 up4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan (hit4) (downCost.drop 17) 2 83074616 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan (hit4) (downCost.drop 17) 1 63542663 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan (hit4) (downCost.drop 16) 2 83074616 0 = false := by
  change scan (hit4) (19531953 :: downCost.drop 17) 2 83074616 0 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 17) 2 83074616 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan (hit4) (downCost.drop 16) 1 63842182 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan (hit4) (downCost.drop 15) 2 83074616 0 = false := by
  change scan (hit4) (19232434 :: downCost.drop 16) 2 83074616 0 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 16) 2 83074616 0
    (by decide) (by decide) down4Chunk2 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan (hit4) (downCost.drop 15) 1 64333635 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan (hit4) (downCost.drop 14) 2 83074616 0 = false := by
  change scan (hit4) (18740981 :: downCost.drop 15) 2 83074616 0 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 15) 2 83074616 0
    (by decide) (by decide) down4Chunk4 down4Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan (hit4) (downCost.drop 14) 1 64878971 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan (hit4) (downCost.drop 13) 2 83074616 0 = false := by
  change scan (hit4) (18195645 :: downCost.drop 14) 2 83074616 0 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 14) 2 83074616 0
    (by decide) (by decide) down4Chunk6 down4Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan (hit4) (downCost.drop 13) 1 65073377 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan (hit4) (downCost.drop 12) 2 83074616 0 = false := by
  change scan (hit4) (18001239 :: downCost.drop 13) 2 83074616 0 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 13) 2 83074616 0
    (by decide) (by decide) down4Chunk8 down4Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan (hit4) (downCost.drop 12) 1 66146628 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan (hit4) (downCost.drop 11) 2 83074616 0 = false := by
  change scan (hit4) (16927988 :: downCost.drop 12) 2 83074616 0 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 12) 2 83074616 0
    (by decide) (by decide) down4Chunk10 down4Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan (hit4) (downCost.drop 11) 1 66382564 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan (hit4) (downCost.drop 10) 2 83074616 0 = false := by
  change scan (hit4) (16692052 :: downCost.drop 11) 2 83074616 0 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 11) 2 83074616 0
    (by decide) (by decide) down4Chunk12 down4Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan (hit4) (downCost.drop 10) 1 66876941 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan (hit4) (downCost.drop 9) 2 83074616 0 = false := by
  change scan (hit4) (16197675 :: downCost.drop 10) 2 83074616 0 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 10) 2 83074616 0
    (by decide) (by decide) down4Chunk14 down4Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan (hit4) (downCost.drop 9) 1 67135694 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan (hit4) (downCost.drop 8) 2 83074616 0 = false := by
  change scan (hit4) (15938922 :: downCost.drop 9) 2 83074616 0 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 9) 2 83074616 0
    (by decide) (by decide) down4Chunk16 down4Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan (hit4) (downCost.drop 8) 1 68860195 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan (hit4) (downCost.drop 7) 2 83074616 0 = false := by
  change scan (hit4) (14214421 :: downCost.drop 8) 2 83074616 0 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 8) 2 83074616 0
    (by decide) (by decide) down4Chunk18 down4Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan (hit4) (downCost.drop 7) 1 70905420 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan (hit4) (downCost.drop 6) 2 83074616 0 = false := by
  change scan (hit4) (12169196 :: downCost.drop 7) 2 83074616 0 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 7) 2 83074616 0
    (by decide) (by decide) down4Chunk20 down4Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan (hit4) (downCost.drop 6) 1 71664855 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan (hit4) (downCost.drop 5) 2 83074616 0 = false := by
  change scan (hit4) (11409761 :: downCost.drop 6) 2 83074616 0 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 6) 2 83074616 0
    (by decide) (by decide) down4Chunk22 down4Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan (hit4) (downCost.drop 5) 1 72059941 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan (hit4) (downCost.drop 4) 2 83074616 0 = false := by
  change scan (hit4) (11014675 :: downCost.drop 5) 2 83074616 0 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 5) 2 83074616 0
    (by decide) (by decide) down4Chunk24 down4Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan (hit4) (downCost.drop 4) 1 72881762 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk28 : scan (hit4) (downCost.drop 3) 2 83074616 0 = false := by
  change scan (hit4) (10192854 :: downCost.drop 4) 2 83074616 0 = false
  exact scan_reassemble (hit4) 10192854 (downCost.drop 4) 2 83074616 0
    (by decide) (by decide) down4Chunk26 down4Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk29 : scan (hit4) (downCost.drop 3) 1 74196400 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk30 : scan (hit4) (downCost.drop 2) 2 83074616 0 = false := by
  change scan (hit4) (8878216 :: downCost.drop 3) 2 83074616 0 = false
  exact scan_reassemble (hit4) 8878216 (downCost.drop 3) 2 83074616 0
    (by decide) (by decide) down4Chunk28 down4Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk31 : scan (hit4) (downCost.drop 2) 1 74657208 8417408 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk32 : scan (hit4) (downCost.drop 1) 2 83074616 0 = false := by
  change scan (hit4) (8417408 :: downCost.drop 2) 2 83074616 0 = false
  exact scan_reassemble (hit4) 8417408 (downCost.drop 2) 2 83074616 0
    (by decide) (by decide) down4Chunk30 down4Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk33 : scan (hit4) (downCost.drop 1) 1 77139389 5935227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan (hit4) (downCost.drop 0) 2 83074616 0 = false := by
  change scan (hit4) (5935227 :: downCost.drop 1) 2 83074616 0 = false
  exact scan_reassemble (hit4) 5935227 (downCost.drop 1) 2 83074616 0
    (by decide) (by decide) down4Chunk32 down4Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 245896218 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 245896218 101125265 2 4 14352635 18050649 downCost upCost queries hit4 downOrder upOrder qBound
  · exact floor ([5935227,8417408] : List ℕ).toFinset downCost.toFinset 2 8417408 14352635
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1.H1 := SparseExchangePoints.answer
