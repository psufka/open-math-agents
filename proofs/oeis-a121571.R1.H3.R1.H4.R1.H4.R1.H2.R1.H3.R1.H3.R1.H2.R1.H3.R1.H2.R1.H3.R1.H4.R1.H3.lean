import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1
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



private def downCost : List ℕ := [8878216,10192854,11014675,11409761,12169196,14214421,15938922,16197675,16692052,16927988,18001239,18195645,18740981,19232434,19531953,19941697,20307062,20419567,20917831,21005438,21246169,21389316,21793888,21885093,21927087,22004290,22039667,22104380,22211826,22275509,22310960,22354926,22367370,22389289,22415561,22422763,22440375,22452920,22459007,22461478,22465443,22469404,22470305,22472086,22472709,22472904,22473133,22473191,22473242]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 247478876+82268805 := by decide +kernel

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
private def hit4 (q : ℕ) : Bool := (if q < 37905505 then (if q < 33883520 then (if q < 31983782 then (if q < 30999514 then (if q < 30494056 then (if q < 30251979 then (if q < 30197989 then (if q < 30151900 then (q == 30088555) else (if q < 30184281 then (q == 30151900) else (q == 30184281))) else (if q < 30228799 then (if q < 30201020 then (q == 30197989) else (q == 30201020)) else (if q < 30229189 then (q == 30228799) else (q == 30229189)))) else (if q < 30384622 then (if q < 30309798 then (if q < 30301099 then (q == 30251979) else (q == 30301099)) else (if q < 30381027 then (q == 30309798) else (q == 30381027))) else (if q < 30463263 then (if q < 30398198 then (q == 30384622) else (q == 30398198)) else (if q < 30491256 then (q == 30463263) else (q == 30491256))))) else (if q < 30758909 then (if q < 30626659 then (if q < 30524866 then (if q < 30509841 then (q == 30494056) else (q == 30509841)) else (if q < 30534492 then (q == 30524866) else (q == 30534492))) else (if q < 30745327 then (if q < 30649475 then (q == 30626659) else (q == 30649475)) else (if q < 30745970 then (q == 30745327) else (q == 30745970)))) else (if q < 30898792 then (if q < 30789719 then (if q < 30787323 then (q == 30758909) else (q == 30787323)) else (if q < 30854540 then (q == 30789719) else (q == 30854540))) else (if q < 30963974 then (if q < 30899435 then (q == 30898792) else (q == 30899435)) else (if q < 30994784 then (q == 30963974) else (q == 30994784)))))) else (if q < 31602075 then (if q < 31410586 then (if q < 31187414 then (if q < 31077445 then (if q < 31052176 then (q == 30999514) else (q == 31052176)) else (if q < 31145733 then (q == 31077445) else (q == 31145733))) else (if q < 31397010 then (if q < 31257241 then (q == 31187414) else (q == 31257241)) else (if q < 31407976 then (q == 31397010) else (q == 31407976)))) else (if q < 31506444 then (if q < 31493373 then (if q < 31492862 then (q == 31410586) else (q == 31492862)) else (if q < 31495472 then (q == 31493373) else (q == 31495472))) else (if q < 31520555 then (if q < 31512974 then (q == 31506444) else (q == 31512974)) else (if q < 31537254 then (q == 31520555) else (q == 31537254))))) else (if q < 31749016 then (if q < 31646327 then (if q < 31632198 then (if q < 31602807 then (q == 31602075) else (q == 31602807)) else (if q < 31633617 then (q == 31632198) else (q == 31633617))) else (if q < 31711509 then (if q < 31648937 then (q == 31646327) else (q == 31648937)) else (if q < 31742319 then (q == 31711509) else (q == 31742319)))) else (if q < 31896074 then (if q < 31799711 then (if q < 31757715 then (q == 31749016) else (q == 31757715)) else (if q < 31832539 then (q == 31799711) else (q == 31832539))) else (if q < 31941973 then (if q < 31911180 then (q == 31896074) else (q == 31911180)) else (if q < 31972783 then (q == 31941973) else (q == 31972783))))))) else (if q < 32985171 then (if q < 32530333 then (if q < 32260509 then (if q < 32124026 then (if q < 32004776 then (q == 31983782) else (if q < 32093216 then (q == 32004776) else (q == 32093216))) else (if q < 32199802 then (if q < 32158121 then (q == 32124026) else (q == 32158121)) else (if q < 32235240 then (q == 32199802) else (q == 32235240)))) else (if q < 32430254 then (if q < 32276789 then (if q < 32268090 then (q == 32260509) else (q == 32268090)) else (if q < 32386483 then (q == 32276789) else (q == 32386483))) else (if q < 32507253 then (if q < 32505250 then (q == 32430254) else (q == 32505250)) else (if q < 32525362 then (q == 32507253) else (q == 32525362))))) else (if q < 32733284 then (if q < 32635331 then (if q < 32593650 then (if q < 32532943 then (q == 32530333) else (q == 32532943)) else (if q < 32616466 then (q == 32593650) else (q == 32616466))) else (if q < 32660718 then (if q < 32658715 then (q == 32635331) else (q == 32658715)) else (if q < 32725900 then (q == 32660718) else (q == 32725900)))) else (if q < 32855893 then (if q < 32842718 then (if q < 32756710 then (q == 32733284) else (q == 32756710)) else (if q < 32844927 then (q == 32842718) else (q == 32844927))) else (if q < 32954361 then (if q < 32873528 then (q == 32855893) else (q == 32873528)) else (if q < 32958721 then (q == 32954361) else (q == 32958721)))))) else (if q < 33504245 then (if q < 33272897 then (if q < 33135985 then (if q < 33044436 then (if q < 33019167 then (q == 32985171) else (q == 33019167)) else (if q < 33112186 then (q == 33044436) else (q == 33112186))) else (if q < 33247628 then (if q < 33161254 then (q == 33135985) else (q == 33161254)) else (if q < 33254788 then (q == 33247628) else (q == 33254788)))) else (if q < 33408253 then (if q < 33364001 then (if q < 33280478 then (q == 33272897) else (q == 33280478)) else (if q < 33382866 then (q == 33364001) else (q == 33382866))) else (if q < 33473435 then (if q < 33431699 then (q == 33408253) else (q == 33431699)) else (if q < 33480819 then (q == 33473435) else (q == 33480819))))) else (if q < 33647719 then (if q < 33590253 then (if q < 33541133 then (if q < 33519641 then (q == 33504245) else (q == 33519641)) else (if q < 33571943 then (q == 33541133) else (q == 33571943))) else (if q < 33606038 then (if q < 33603428 then (q == 33590253) else (q == 33603428)) else (if q < 33621063 then (q == 33606038) else (q == 33621063)))) else (if q < 33766702 then (if q < 33716007 then (if q < 33673106 then (q == 33647719) else (q == 33673106)) else (if q < 33724706 then (q == 33716007) else (q == 33724706))) else (if q < 33859669 then (if q < 33834400 then (q == 33766702) else (q == 33834400)) else (if q < 33878171 then (q == 33859669) else (q == 33878171)))))))) else (if q < 35850511 then (if q < 34928736 then (if q < 34507378 then (if q < 34319478 then (if q < 34179234 then (if q < 33978250 then (q == 33883520) else (if q < 34166793 then (q == 33978250) else (q == 34166793))) else (if q < 34283611 then (if q < 34267176 then (q == 34179234) else (q == 34267176)) else (if q < 34288668 then (q == 34283611) else (q == 34288668)))) else (if q < 34420641 then (if q < 34367134 then (if q < 34363539 then (q == 34319478) else (q == 34363539)) else (if q < 34395254 then (q == 34367134) else (q == 34395254))) else (if q < 34476568 then (if q < 34472241 then (q == 34420641) else (q == 34472241)) else (if q < 34492353 then (q == 34476568) else (q == 34492353))))) else (if q < 34728395 then (if q < 34625706 then (if q < 34581935 then (if q < 34517004 then (q == 34507378) else (q == 34517004)) else (if q < 34609171 then (q == 34581935) else (q == 34609171))) else (if q < 34702705 then (if q < 34700275 then (q == 34625706) else (q == 34700275)) else (if q < 34725785 then (q == 34702705) else (q == 34725785)))) else (if q < 34840519 then (if q < 34809709 then (if q < 34769835 then (q == 34728395) else (q == 34769835)) else (if q < 34811918 then (q == 34809709) else (q == 34811918))) else (if q < 34856170 then (if q < 34853948 then (q == 34840519) else (q == 34853948)) else (if q < 34921352 then (q == 34856170) else (q == 34921352)))))) else (if q < 35519766 then (if q < 35214619 then (if q < 35038170 then (if q < 34982026 then (if q < 34952162 then (q == 34928736) else (q == 34952162)) else (if q < 35007413 then (q == 34982026) else (q == 35007413))) else (if q < 35102976 then (if q < 35068980 then (q == 35038170) else (q == 35068980)) else (if q < 35128245 then (q == 35102976) else (q == 35128245)))) else (if q < 35379522 then (if q < 35331437 then (if q < 35239888 then (q == 35214619) else (q == 35239888)) else (if q < 35356706 then (q == 35331437) else (q == 35356706))) else (if q < 35486632 then (if q < 35447810 then (q == 35379522) else (q == 35447810)) else (if q < 35488956 then (q == 35486632) else (q == 35488956))))) else (if q < 35715093 then (if q < 35614710 then (if q < 35588054 then (if q < 35557244 then (q == 35519766) else (q == 35557244)) else (if q < 35603450 then (q == 35588054) else (q == 35603450))) else (if q < 35710053 then (if q < 35640097 then (q == 35614710) else (q == 35640097)) else (if q < 35712663 then (q == 35710053) else (q == 35712663)))) else (if q < 35815051 then (if q < 35756915 then (if q < 35731528 then (q == 35715093) else (q == 35731528)) else (if q < 35782223 then (q == 35756915) else (q == 35782223))) else (if q < 35822097 then (if q < 35819487 then (q == 35815051) else (q == 35819487)) else (if q < 35850297 then (q == 35822097) else (q == 35850297))))))) else (if q < 37035971 then (if q < 36460198 then (if q < 36217752 then (if q < 35955295 then (if q < 35868558 then (if q < 35852907 then (q == 35850511) else (q == 35852907)) else (if q < 35924485 then (q == 35868558) else (q == 35924485))) else (if q < 36115364 then (if q < 36112754 then (q == 35955295) else (q == 36112754)) else (if q < 36140633 then (q == 36115364) else (q == 36140633)))) else (if q < 36350985 then (if q < 36250602 then (if q < 36234167 then (q == 36217752) else (q == 36234167)) else (if q < 36301865 then (q == 36250602) else (q == 36301865))) else (if q < 36387632 then (if q < 36362245 then (q == 36350985) else (q == 36362245)) else (if q < 36455330 then (q == 36387632) else (q == 36455330))))) else (if q < 36702830 then (if q < 36569632 then (if q < 36504450 then (if q < 36479063 then (q == 36460198) else (q == 36479063)) else (if q < 36562586 then (q == 36504450) else (q == 36562586))) else (if q < 36600442 then (if q < 36576162 then (q == 36569632) else (q == 36576162)) else (if q < 36672020 then (q == 36600442) else (q == 36672020)))) else (if q < 36936873 then (if q < 36862899 then (if q < 36827439 then (q == 36702830) else (q == 36827439)) else (if q < 36895727 then (q == 36862899) else (q == 36895727))) else (if q < 36967683 then (if q < 36965287 then (q == 36936873) else (q == 36965287)) else (if q < 37005161 then (q == 36967683) else (q == 37005161)))))) else (if q < 37560671 then (if q < 37298214 then (if q < 37230140 then (if q < 37157970 then (if q < 37049400 then (q == 37035971) else (q == 37049400)) else (if q < 37202865 then (q == 37157970) else (q == 37202865))) else (if q < 37262990 then (if q < 37237300 then (q == 37230140) else (q == 37237300)) else (if q < 37267404 then (q == 37262990) else (q == 37267404)))) else (if q < 37390765 then (if q < 37323697 then (if q < 37298428 then (q == 37298214) else (q == 37298428)) else (if q < 37346513 then (q == 37323697) else (q == 37346513))) else (if q < 37463331 then (if q < 37455947 then (q == 37390765) else (q == 37455947)) else (if q < 37486757 then (q == 37463331) else (q == 37486757))))) else (if q < 37684408 then (if q < 37585940 then (if q < 37572765 then (if q < 37570441 then (q == 37560671) else (q == 37570441)) else (if q < 37574974 then (q == 37572765) else (q == 37574974))) else (if q < 37603575 then (if q < 37588550 then (q == 37585940) else (q == 37588550)) else (if q < 37682084 then (q == 37603575) else (q == 37682084)))) else (if q < 37749214 then (if q < 37715218 then (if q < 37698519 then (q == 37684408) else (q == 37698519)) else (if q < 37723906 then (q == 37715218) else (q == 37723906))) else (if q < 37835549 then (if q < 37798902 then (q == 37749214) else (q == 37798902)) else (if q < 37866032 then (q == 37835549) else (q == 37866032))))))))) else (if q < 44052644 then (if q < 40442710 then (if q < 38934674 then (if q < 38336085 then (if q < 38048359 then (if q < 37977675 then (if q < 37908115 then (q == 37905505) else (if q < 37952367 then (q == 37908115) else (q == 37952367))) else (if q < 38017549 then (if q < 38014939 then (q == 37977675) else (q == 38014939)) else (if q < 38045749 then (q == 38017549) else (q == 38045749)))) else (if q < 38301990 then (if q < 38249688 then (if q < 38161746 then (q == 38048359) else (q == 38161746)) else (if q < 38271180 then (q == 38249688) else (q == 38271180))) else (if q < 38310816 then (if q < 38308206 then (q == 38301990) else (q == 38308206)) else (if q < 38317976 then (q == 38310816) else (q == 38317976))))) else (if q < 38708297 then (if q < 38564447 then (if q < 38446054 then (if q < 38403153 then (q == 38336085) else (q == 38403153)) else (if q < 38471441 then (q == 38446054) else (q == 38471441))) else (if q < 38582829 then (if q < 38580219 then (q == 38564447) else (q == 38580219)) else (if q < 38685217 then (q == 38582829) else (q == 38685217)))) else (if q < 38794430 then (if q < 38733684 then (if q < 38710907 then (q == 38708297) else (q == 38710907)) else (if q < 38736294 then (q == 38733684) else (q == 38736294))) else (if q < 38903864 then (if q < 38838682 then (q == 38794430) else (q == 38838682)) else (if q < 38911248 then (q == 38903864) else (q == 38911248)))))) else (if q < 39658783 then (if q < 39432752 then (if q < 39313949 then (if q < 39051492 then (if q < 39020682 then (q == 38934674) else (q == 39020682)) else (if q < 39197131 then (q == 39051492) else (q == 39197131))) else (if q < 39347866 then (if q < 39330364 then (q == 39313949) else (q == 39330364)) else (if q < 39430322 then (q == 39347866) else (q == 39430322)))) else (if q < 39541965 then (if q < 39483829 then (if q < 39458442 then (q == 39432752) else (q == 39458442)) else (if q < 39539756 then (q == 39483829) else (q == 39539756))) else (if q < 39586217 then (if q < 39570566 then (q == 39541965) else (q == 39570566)) else (if q < 39651399 then (q == 39586217) else (q == 39651399))))) else (if q < 39919358 then (if q < 39768217 then (if q < 39697605 then (if q < 39682209 then (q == 39658783) else (q == 39682209)) else (if q < 39765893 then (q == 39697605) else (q == 39765893))) else (if q < 39833023 then (if q < 39799027 then (q == 39768217) else (q == 39799027)) else (if q < 39851070 then (q == 39833023) else (q == 39851070)))) else (if q < 40181601 then (if q < 40028136 then (if q < 39944666 then (q == 39919358) else (q == 39944666)) else (if q < 40061484 then (q == 40028136) else (q == 40061484))) else (if q < 40333497 then (if q < 40216679 then (q == 40181601) else (q == 40216679)) else (if q < 40370144 then (q == 40333497) else (q == 40370144))))))) else (if q < 41997451 then (if q < 41018483 then (if q < 40775671 then (if q < 40486962 then (if q < 40445140 then (q == 40442710) else (if q < 40470223 then (q == 40445140) else (q == 40470223))) else (if q < 40582954 then (if q < 40552144 then (q == 40486962) else (q == 40552144)) else (if q < 40598605 then (q == 40582954) else (q == 40598605)))) else (if q < 40878239 then (if q < 40795783 then (if q < 40778281 then (q == 40775671) else (q == 40778281)) else (if q < 40845411 then (q == 40795783) else (q == 40845411))) else (if q < 40931746 then (if q < 40929136 then (q == 40878239) else (q == 40929136)) else (if q < 40987673 then (q == 40931746) else (q == 40987673))))) else (if q < 41735208 then (if q < 41431675 then (if q < 41185377 then (if q < 41031912 then (q == 41018483) else (q == 41031912)) else (if q < 41280940 then (q == 41185377) else (q == 41280940))) else (if q < 41625774 then (if q < 41543318 then (q == 41431675) else (q == 41543318)) else (if q < 41664596 then (q == 41625774) else (q == 41664596)))) else (if q < 41888017 then (if q < 41781414 then (if q < 41766018 then (q == 41735208) else (q == 41766018)) else (if q < 41818061 then (q == 41781414) else (q == 41818061))) else (if q < 41918140 then (if q < 41890627 then (q == 41888017) else (q == 41890627)) else (if q < 41934879 then (q == 41918140) else (q == 41934879)))))) else (if q < 42682414 then (if q < 42412131 then (if q < 42030871 then (if q < 42028261 then (if q < 42000061 then (q == 41997451) else (q == 42000061)) else (if q < 42028475 then (q == 42028261) else (q == 42028475))) else (if q < 42293328 then (if q < 42290718 then (q == 42030871) else (q == 42290718)) else (if q < 42300488 then (q == 42293328) else (q == 42300488)))) else (if q < 42554032 then (if q < 42453953 then (if q < 42444063 then (q == 42412131) else (q == 42444063)) else (if q < 42528949 then (q == 42453953) else (q == 42528949))) else (if q < 42638162 then (if q < 42565596 then (q == 42554032) else (q == 42565596)) else (if q < 42665675 then (q == 42638162) else (q == 42665675))))) else (if q < 43627127 then (if q < 43040863 then (if q < 42778406 then (if q < 42747596 then (q == 42682414) else (q == 42747596)) else (if q < 42879592 then (q == 42778406) else (q == 42879592))) else (if q < 43466341 then (if q < 43312876 then (q == 43040863) else (q == 43312876)) else (if q < 43566420 then (q == 43466341) else (q == 43566420)))) else (if q < 43790187 then (if q < 43748405 then (if q < 43649943 then (q == 43627127) else (q == 43649943)) else (if q < 43759377 then (q == 43748405) else (q == 43759377))) else (if q < 43901870 then (if q < 43891980 then (q == 43790187) else (q == 43891980)) else (if q < 44001949 then (q == 43901870) else (q == 44001949)))))))) else (if q < 48941592 then (if q < 46648187 then (if q < 45508328 then (if q < 44760793 then (if q < 44639515 then (if q < 44411054 then (q == 44052644) else (if q < 44495940 then (q == 44411054) else (q == 44495940))) else (if q < 44749484 then (if q < 44649405 then (q == 44639515) else (q == 44649405)) else (if q < 44758183 then (q == 44749484) else (q == 44758183)))) else (if q < 45097860 then (if q < 44914258 then (if q < 44911648 then (q == 44760793) else (q == 44911648)) else (if q < 45014337 then (q == 44914258) else (q == 45014337))) else (if q < 45238104 then (if q < 45207294 then (q == 45097860) else (q == 45207294)) else (if q < 45500561 then (q == 45238104) else (q == 45500561))))) else (if q < 45858971 then (if q < 45733752 then (if q < 45533411 then (if q < 45525830 then (q == 45508328) else (q == 45525830)) else (if q < 45661793 then (q == 45533411) else (q == 45661793))) else (if q < 45843186 then (if q < 45761872 then (q == 45733752) else (q == 45761872)) else (if q < 45845395 then (q == 45843186) else (q == 45845395)))) else (if q < 46136453 then (if q < 45954829 then (if q < 45873996 then (q == 45858971) else (q == 45873996)) else (if q < 45985639 then (q == 45954829) else (q == 45985639))) else (if q < 46520109 then (if q < 46248096 then (q == 46136453) else (q == 46248096)) else (if q < 46606506 then (q == 46520109) else (q == 46606506)))))) else (if q < 48069448 then (if q < 47291103 then (if q < 46886384 then (if q < 46746140 then (if q < 46673574 then (q == 46648187) else (q == 46673574)) else (if q < 46855574 then (q == 46746140) else (q == 46855574))) else (if q < 47148841 then (if q < 46981328 then (q == 46886384) else (q == 46981328)) else (if q < 47181669 then (q == 47148841) else (q == 47181669)))) else (if q < 47728863 then (if q < 47584370 then (if q < 47321913 then (q == 47291103) else (q == 47321913)) else (if q < 47609639 then (q == 47584370) else (q == 47609639))) else (if q < 47968026 then (if q < 47929204 then (q == 47728863) else (q == 47929204)) else (if q < 48038638 then (q == 47968026) else (q == 48038638))))) else (if q < 48622027 then (if q < 48331905 then (if q < 48194057 then (if q < 48121491 then (q == 48069448) else (q == 48121491)) else (if q < 48303491 then (q == 48194057) else (q == 48303491))) else (if q < 48596758 then (if q < 48334301 then (q == 48331905) else (q == 48334301)) else (if q < 48603918 then (q == 48596758) else (q == 48603918)))) else (if q < 48757383 then (if q < 48715561 then (if q < 48713131 then (q == 48622027) else (q == 48713131)) else (if q < 48731996 then (q == 48715561) else (q == 48731996))) else (if q < 48853375 then (if q < 48822565 then (q == 48757383) else (q == 48822565)) else (if q < 48869026 then (q == 48853375) else (q == 48869026))))))) else (if q < 51965223 then (if q < 50301292 then (if q < 49827907 then (if q < 49344293 then (if q < 49081836 then (if q < 49051026 then (q == 48941592) else (q == 49051026)) else (if q < 49115832 then (q == 49081836) else (q == 49115832))) else (if q < 49744384 then (if q < 49616306 then (q == 49344293) else (q == 49616306)) else (if q < 49769771 then (q == 49744384) else (q == 49769771)))) else (if q < 50161048 then (if q < 49968151 then (if q < 49937341 then (q == 49827907) else (q == 49937341)) else (if q < 50051835 then (q == 49968151) else (q == 50051835))) else (if q < 50230608 then (if q < 50205300 then (q == 50161048) else (q == 50205300)) else (if q < 50270482 then (q == 50230608) else (q == 50270482))))) else (if q < 51064223 then (if q < 50908583 then (if q < 50589018 then (if q < 50563749 then (q == 50301292) else (q == 50563749)) else (if q < 50799370 then (q == 50589018) else (q == 50799370))) else (if q < 51018017 then (if q < 50952835 then (q == 50908583) else (q == 50952835)) else (if q < 51048827 then (q == 51018017) else (q == 51048827)))) else (if q < 51711375 then (if q < 51311284 then (if q < 51217688 then (q == 51064223) else (q == 51217688)) else (if q < 51583297 then (q == 51311284) else (q == 51583297))) else (if q < 51811758 then (if q < 51736762 then (q == 51711375) else (q == 51736762)) else (if q < 51911716 then (q == 51811758) else (q == 51911716)))))) else (if q < 54935347 then (if q < 53033538 then (if q < 52698073 then (if q < 52051960 then (if q < 52021150 then (q == 51965223) else (q == 52021150)) else (if q < 52314417 then (q == 52051960) else (q == 52314417))) else (if q < 52924104 then (if q < 52851538 then (q == 52698073) else (q == 52851538)) else (if q < 53031214 then (q == 52924104) else (q == 53031214)))) else (if q < 53778749 then (if q < 53184679 then (if q < 53064348 then (q == 53033538) else (q == 53064348)) else (if q < 53326805 then (q == 53184679) else (q == 53326805))) else (if q < 54781882 then (if q < 53932214 then (q == 53778749) else (q == 53932214)) else (if q < 54891095 then (q == 54781882) else (q == 54891095))))) else (if q < 57914726 then (if q < 55794270 then (if q < 55031339 then (if q < 55000529 then (q == 54935347) else (q == 55000529)) else (if q < 55293796 then (q == 55031339) else (q == 55293796))) else (if q < 56892448 then (if q < 55947735 then (q == 55794270) else (q == 55947735)) else (if q < 57761261 then (q == 56892448) else (q == 57761261)))) else (if q < 61334769 then (if q < 61194525 then (if q < 58014805 then (q == 57914726) else (q == 58014805)) else (if q < 61303959 then (q == 61194525) else (q == 61303959))) else (if q < 64064691 then (if q < 61597226 then (q == 61334769) else (q == 61597226)) else (if q < 64218156 then (q == 64064691) else (q == 64218156))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 247478876 30085745 hit4) (upCost.drop 0) 4 52183060 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan (hit4) (downCost.drop 15) 3 64218156 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan (hit4) (downCost.drop 15) 2 44686203 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan (hit4) (downCost.drop 14) 3 64218156 0 = false := by
  change scan (hit4) (19531953 :: downCost.drop 15) 3 64218156 0 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 15) 3 64218156 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan (hit4) (downCost.drop 15) 2 44985722 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan (hit4) (downCost.drop 15) 1 25453769 38764387 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan (hit4) (downCost.drop 14) 2 44985722 19232434 = false := by
  change scan (hit4) (19531953 :: downCost.drop 15) 2 44985722 19232434 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 15) 2 44985722 19232434
    (by decide) (by decide) down4Chunk3 down4Chunk4

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan (hit4) (downCost.drop 13) 3 64218156 0 = false := by
  change scan (hit4) (19232434 :: downCost.drop 14) 3 64218156 0 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 14) 3 64218156 0
    (by decide) (by decide) down4Chunk2 down4Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan (hit4) (downCost.drop 15) 2 45477175 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan (hit4) (downCost.drop 15) 1 25945222 38272934 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan (hit4) (downCost.drop 14) 2 45477175 18740981 = false := by
  change scan (hit4) (19531953 :: downCost.drop 15) 2 45477175 18740981 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 15) 2 45477175 18740981
    (by decide) (by decide) down4Chunk7 down4Chunk8

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan (hit4) (downCost.drop 14) 1 26244741 37973415 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan (hit4) (downCost.drop 13) 2 45477175 18740981 = false := by
  change scan (hit4) (19232434 :: downCost.drop 14) 2 45477175 18740981 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 14) 2 45477175 18740981
    (by decide) (by decide) down4Chunk9 down4Chunk10

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan (hit4) (downCost.drop 12) 3 64218156 0 = false := by
  change scan (hit4) (18740981 :: downCost.drop 13) 3 64218156 0 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 13) 3 64218156 0
    (by decide) (by decide) down4Chunk6 down4Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan (hit4) (downCost.drop 15) 2 46022511 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan (hit4) (downCost.drop 15) 1 26490558 37727598 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan (hit4) (downCost.drop 14) 2 46022511 18195645 = false := by
  change scan (hit4) (19531953 :: downCost.drop 15) 2 46022511 18195645 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 15) 2 46022511 18195645
    (by decide) (by decide) down4Chunk13 down4Chunk14

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan (hit4) (downCost.drop 14) 1 26790077 37428079 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan (hit4) (downCost.drop 13) 2 46022511 18195645 = false := by
  change scan (hit4) (19232434 :: downCost.drop 14) 2 46022511 18195645 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 14) 2 46022511 18195645
    (by decide) (by decide) down4Chunk15 down4Chunk16

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan (hit4) (downCost.drop 13) 1 27281530 36936626 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan (hit4) (downCost.drop 12) 2 46022511 18195645 = false := by
  change scan (hit4) (18740981 :: downCost.drop 13) 2 46022511 18195645 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 13) 2 46022511 18195645
    (by decide) (by decide) down4Chunk17 down4Chunk18

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan (hit4) (downCost.drop 11) 3 64218156 0 = false := by
  change scan (hit4) (18195645 :: downCost.drop 12) 3 64218156 0 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 12) 3 64218156 0
    (by decide) (by decide) down4Chunk12 down4Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan (hit4) (downCost.drop 15) 2 46216917 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan (hit4) (downCost.drop 15) 1 26684964 37533192 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan (hit4) (downCost.drop 14) 2 46216917 18001239 = false := by
  change scan (hit4) (19531953 :: downCost.drop 15) 2 46216917 18001239 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 15) 2 46216917 18001239
    (by decide) (by decide) down4Chunk21 down4Chunk22

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan (hit4) (downCost.drop 14) 1 26984483 37233673 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan (hit4) (downCost.drop 13) 2 46216917 18001239 = false := by
  change scan (hit4) (19232434 :: downCost.drop 14) 2 46216917 18001239 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 14) 2 46216917 18001239
    (by decide) (by decide) down4Chunk23 down4Chunk24

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan (hit4) (downCost.drop 13) 1 27475936 36742220 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan (hit4) (downCost.drop 12) 2 46216917 18001239 = false := by
  change scan (hit4) (18740981 :: downCost.drop 13) 2 46216917 18001239 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 13) 2 46216917 18001239
    (by decide) (by decide) down4Chunk25 down4Chunk26

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk28 : scan (hit4) (downCost.drop 12) 1 28021272 36196884 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk29 : scan (hit4) (downCost.drop 11) 2 46216917 18001239 = false := by
  change scan (hit4) (18195645 :: downCost.drop 12) 2 46216917 18001239 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 12) 2 46216917 18001239
    (by decide) (by decide) down4Chunk27 down4Chunk28

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk30 : scan (hit4) (downCost.drop 10) 3 64218156 0 = false := by
  change scan (hit4) (18001239 :: downCost.drop 11) 3 64218156 0 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 11) 3 64218156 0
    (by decide) (by decide) down4Chunk20 down4Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk31 : scan (hit4) (downCost.drop 15) 2 47290168 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk32 : scan (hit4) (downCost.drop 15) 1 27758215 36459941 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk33 : scan (hit4) (downCost.drop 14) 2 47290168 16927988 = false := by
  change scan (hit4) (19531953 :: downCost.drop 15) 2 47290168 16927988 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 15) 2 47290168 16927988
    (by decide) (by decide) down4Chunk31 down4Chunk32

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk34 : scan (hit4) (downCost.drop 14) 1 28057734 36160422 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk35 : scan (hit4) (downCost.drop 13) 2 47290168 16927988 = false := by
  change scan (hit4) (19232434 :: downCost.drop 14) 2 47290168 16927988 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 14) 2 47290168 16927988
    (by decide) (by decide) down4Chunk33 down4Chunk34

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk36 : scan (hit4) (downCost.drop 13) 1 28549187 35668969 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk37 : scan (hit4) (downCost.drop 12) 2 47290168 16927988 = false := by
  change scan (hit4) (18740981 :: downCost.drop 13) 2 47290168 16927988 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 13) 2 47290168 16927988
    (by decide) (by decide) down4Chunk35 down4Chunk36

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk38 : scan (hit4) (downCost.drop 12) 1 29094523 35123633 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk39 : scan (hit4) (downCost.drop 11) 2 47290168 16927988 = false := by
  change scan (hit4) (18195645 :: downCost.drop 12) 2 47290168 16927988 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 12) 2 47290168 16927988
    (by decide) (by decide) down4Chunk37 down4Chunk38

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk40 : scan (hit4) (downCost.drop 11) 1 29288929 34929227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk41 : scan (hit4) (downCost.drop 10) 2 47290168 16927988 = false := by
  change scan (hit4) (18001239 :: downCost.drop 11) 2 47290168 16927988 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 11) 2 47290168 16927988
    (by decide) (by decide) down4Chunk39 down4Chunk40

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk42 : scan (hit4) (downCost.drop 9) 3 64218156 0 = false := by
  change scan (hit4) (16927988 :: downCost.drop 10) 3 64218156 0 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 10) 3 64218156 0
    (by decide) (by decide) down4Chunk30 down4Chunk41

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk43 : scan (hit4) (downCost.drop 15) 2 47526104 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk44 : scan (hit4) (downCost.drop 15) 1 27994151 36224005 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk45 : scan (hit4) (downCost.drop 14) 2 47526104 16692052 = false := by
  change scan (hit4) (19531953 :: downCost.drop 15) 2 47526104 16692052 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 15) 2 47526104 16692052
    (by decide) (by decide) down4Chunk43 down4Chunk44

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk46 : scan (hit4) (downCost.drop 14) 1 28293670 35924486 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk47 : scan (hit4) (downCost.drop 13) 2 47526104 16692052 = false := by
  change scan (hit4) (19232434 :: downCost.drop 14) 2 47526104 16692052 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 14) 2 47526104 16692052
    (by decide) (by decide) down4Chunk45 down4Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk48 : scan (hit4) (downCost.drop 13) 1 28785123 35433033 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk49 : scan (hit4) (downCost.drop 12) 2 47526104 16692052 = false := by
  change scan (hit4) (18740981 :: downCost.drop 13) 2 47526104 16692052 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 13) 2 47526104 16692052
    (by decide) (by decide) down4Chunk47 down4Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk50 : scan (hit4) (downCost.drop 12) 1 29330459 34887697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk51 : scan (hit4) (downCost.drop 11) 2 47526104 16692052 = false := by
  change scan (hit4) (18195645 :: downCost.drop 12) 2 47526104 16692052 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 12) 2 47526104 16692052
    (by decide) (by decide) down4Chunk49 down4Chunk50

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk52 : scan (hit4) (downCost.drop 11) 1 29524865 34693291 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk53 : scan (hit4) (downCost.drop 10) 2 47526104 16692052 = false := by
  change scan (hit4) (18001239 :: downCost.drop 11) 2 47526104 16692052 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 11) 2 47526104 16692052
    (by decide) (by decide) down4Chunk51 down4Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk54 : scan (hit4) (downCost.drop 10) 1 30598116 33620040 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk55 : scan (hit4) (downCost.drop 9) 2 47526104 16692052 = false := by
  change scan (hit4) (16927988 :: downCost.drop 10) 2 47526104 16692052 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 10) 2 47526104 16692052
    (by decide) (by decide) down4Chunk53 down4Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk56 : scan (hit4) (downCost.drop 8) 3 64218156 0 = false := by
  change scan (hit4) (16692052 :: downCost.drop 9) 3 64218156 0 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 9) 3 64218156 0
    (by decide) (by decide) down4Chunk42 down4Chunk55

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk57 : scan (hit4) (downCost.drop 15) 2 48020481 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk58 : scan (hit4) (downCost.drop 15) 1 28488528 35729628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk59 : scan (hit4) (downCost.drop 14) 2 48020481 16197675 = false := by
  change scan (hit4) (19531953 :: downCost.drop 15) 2 48020481 16197675 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 15) 2 48020481 16197675
    (by decide) (by decide) down4Chunk57 down4Chunk58

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk60 : scan (hit4) (downCost.drop 14) 1 28788047 35430109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk61 : scan (hit4) (downCost.drop 13) 2 48020481 16197675 = false := by
  change scan (hit4) (19232434 :: downCost.drop 14) 2 48020481 16197675 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 14) 2 48020481 16197675
    (by decide) (by decide) down4Chunk59 down4Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk62 : scan (hit4) (downCost.drop 13) 1 29279500 34938656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk63 : scan (hit4) (downCost.drop 12) 2 48020481 16197675 = false := by
  change scan (hit4) (18740981 :: downCost.drop 13) 2 48020481 16197675 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 13) 2 48020481 16197675
    (by decide) (by decide) down4Chunk61 down4Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk64 : scan (hit4) (downCost.drop 12) 1 29824836 34393320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk65 : scan (hit4) (downCost.drop 11) 2 48020481 16197675 = false := by
  change scan (hit4) (18195645 :: downCost.drop 12) 2 48020481 16197675 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 12) 2 48020481 16197675
    (by decide) (by decide) down4Chunk63 down4Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk66 : scan (hit4) (downCost.drop 11) 1 30019242 34198914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk67 : scan (hit4) (downCost.drop 10) 2 48020481 16197675 = false := by
  change scan (hit4) (18001239 :: downCost.drop 11) 2 48020481 16197675 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 11) 2 48020481 16197675
    (by decide) (by decide) down4Chunk65 down4Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk68 : scan (hit4) (downCost.drop 10) 1 31092493 33125663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk69 : scan (hit4) (downCost.drop 9) 2 48020481 16197675 = false := by
  change scan (hit4) (16927988 :: downCost.drop 10) 2 48020481 16197675 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 10) 2 48020481 16197675
    (by decide) (by decide) down4Chunk67 down4Chunk68

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk70 : scan (hit4) (downCost.drop 9) 1 31328429 32889727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk71 : scan (hit4) (downCost.drop 8) 2 48020481 16197675 = false := by
  change scan (hit4) (16692052 :: downCost.drop 9) 2 48020481 16197675 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 9) 2 48020481 16197675
    (by decide) (by decide) down4Chunk69 down4Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk72 : scan (hit4) (downCost.drop 7) 3 64218156 0 = false := by
  change scan (hit4) (16197675 :: downCost.drop 8) 3 64218156 0 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 8) 3 64218156 0
    (by decide) (by decide) down4Chunk56 down4Chunk71

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk73 : scan (hit4) (downCost.drop 15) 2 48279234 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk74 : scan (hit4) (downCost.drop 15) 1 28747281 35470875 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk75 : scan (hit4) (downCost.drop 14) 2 48279234 15938922 = false := by
  change scan (hit4) (19531953 :: downCost.drop 15) 2 48279234 15938922 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 15) 2 48279234 15938922
    (by decide) (by decide) down4Chunk73 down4Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk76 : scan (hit4) (downCost.drop 14) 1 29046800 35171356 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk77 : scan (hit4) (downCost.drop 13) 2 48279234 15938922 = false := by
  change scan (hit4) (19232434 :: downCost.drop 14) 2 48279234 15938922 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 14) 2 48279234 15938922
    (by decide) (by decide) down4Chunk75 down4Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk78 : scan (hit4) (downCost.drop 13) 1 29538253 34679903 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk79 : scan (hit4) (downCost.drop 12) 2 48279234 15938922 = false := by
  change scan (hit4) (18740981 :: downCost.drop 13) 2 48279234 15938922 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 13) 2 48279234 15938922
    (by decide) (by decide) down4Chunk77 down4Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk80 : scan (hit4) (downCost.drop 12) 1 30083589 34134567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk81 : scan (hit4) (downCost.drop 11) 2 48279234 15938922 = false := by
  change scan (hit4) (18195645 :: downCost.drop 12) 2 48279234 15938922 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 12) 2 48279234 15938922
    (by decide) (by decide) down4Chunk79 down4Chunk80

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk82 : scan (hit4) (downCost.drop 11) 1 30277995 33940161 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk83 : scan (hit4) (downCost.drop 10) 2 48279234 15938922 = false := by
  change scan (hit4) (18001239 :: downCost.drop 11) 2 48279234 15938922 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 11) 2 48279234 15938922
    (by decide) (by decide) down4Chunk81 down4Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk84 : scan (hit4) (downCost.drop 10) 1 31351246 32866910 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk85 : scan (hit4) (downCost.drop 9) 2 48279234 15938922 = false := by
  change scan (hit4) (16927988 :: downCost.drop 10) 2 48279234 15938922 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 10) 2 48279234 15938922
    (by decide) (by decide) down4Chunk83 down4Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk86 : scan (hit4) (downCost.drop 9) 1 31587182 32630974 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk87 : scan (hit4) (downCost.drop 8) 2 48279234 15938922 = false := by
  change scan (hit4) (16692052 :: downCost.drop 9) 2 48279234 15938922 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 9) 2 48279234 15938922
    (by decide) (by decide) down4Chunk85 down4Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk88 : scan (hit4) (downCost.drop 8) 1 32081559 32136597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk89 : scan (hit4) (downCost.drop 7) 2 48279234 15938922 = false := by
  change scan (hit4) (16197675 :: downCost.drop 8) 2 48279234 15938922 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 8) 2 48279234 15938922
    (by decide) (by decide) down4Chunk87 down4Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk90 : scan (hit4) (downCost.drop 6) 3 64218156 0 = false := by
  change scan (hit4) (15938922 :: downCost.drop 7) 3 64218156 0 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 7) 3 64218156 0
    (by decide) (by decide) down4Chunk72 down4Chunk89

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk91 : scan (hit4) (downCost.drop 15) 2 50003735 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk92 : scan (hit4) (downCost.drop 15) 1 30471782 33746374 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk93 : scan (hit4) (downCost.drop 14) 2 50003735 14214421 = false := by
  change scan (hit4) (19531953 :: downCost.drop 15) 2 50003735 14214421 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 15) 2 50003735 14214421
    (by decide) (by decide) down4Chunk91 down4Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk94 : scan (hit4) (downCost.drop 14) 1 30771301 33446855 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk95 : scan (hit4) (downCost.drop 13) 2 50003735 14214421 = false := by
  change scan (hit4) (19232434 :: downCost.drop 14) 2 50003735 14214421 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 14) 2 50003735 14214421
    (by decide) (by decide) down4Chunk93 down4Chunk94

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk96 : scan (hit4) (downCost.drop 13) 1 31262754 32955402 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk97 : scan (hit4) (downCost.drop 12) 2 50003735 14214421 = false := by
  change scan (hit4) (18740981 :: downCost.drop 13) 2 50003735 14214421 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 13) 2 50003735 14214421
    (by decide) (by decide) down4Chunk95 down4Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk98 : scan (hit4) (downCost.drop 12) 1 31808090 32410066 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk99 : scan (hit4) (downCost.drop 11) 2 50003735 14214421 = false := by
  change scan (hit4) (18195645 :: downCost.drop 12) 2 50003735 14214421 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 12) 2 50003735 14214421
    (by decide) (by decide) down4Chunk97 down4Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk100 : scan (hit4) (downCost.drop 11) 1 32002496 32215660 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk101 : scan (hit4) (downCost.drop 10) 2 50003735 14214421 = false := by
  change scan (hit4) (18001239 :: downCost.drop 11) 2 50003735 14214421 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 11) 2 50003735 14214421
    (by decide) (by decide) down4Chunk99 down4Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk102 : scan (hit4) (downCost.drop 10) 1 33075747 31142409 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk103 : scan (hit4) (downCost.drop 9) 2 50003735 14214421 = false := by
  change scan (hit4) (16927988 :: downCost.drop 10) 2 50003735 14214421 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 10) 2 50003735 14214421
    (by decide) (by decide) down4Chunk101 down4Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk104 : scan (hit4) (downCost.drop 9) 1 33311683 30906473 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk105 : scan (hit4) (downCost.drop 8) 2 50003735 14214421 = false := by
  change scan (hit4) (16692052 :: downCost.drop 9) 2 50003735 14214421 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 9) 2 50003735 14214421
    (by decide) (by decide) down4Chunk103 down4Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk106 : scan (hit4) (downCost.drop 8) 1 33806060 30412096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk107 : scan (hit4) (downCost.drop 7) 2 50003735 14214421 = false := by
  change scan (hit4) (16197675 :: downCost.drop 8) 2 50003735 14214421 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 8) 2 50003735 14214421
    (by decide) (by decide) down4Chunk105 down4Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk108 : scan (hit4) (downCost.drop 7) 1 34064813 30153343 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk109 : scan (hit4) (downCost.drop 6) 2 50003735 14214421 = false := by
  change scan (hit4) (15938922 :: downCost.drop 7) 2 50003735 14214421 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 7) 2 50003735 14214421
    (by decide) (by decide) down4Chunk107 down4Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk110 : scan (hit4) (downCost.drop 5) 3 64218156 0 = false := by
  change scan (hit4) (14214421 :: downCost.drop 6) 3 64218156 0 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 6) 3 64218156 0
    (by decide) (by decide) down4Chunk90 down4Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk111 : scan (hit4) (downCost.drop 15) 2 52048960 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk112 : scan (hit4) (downCost.drop 15) 1 32517007 31701149 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk113 : scan (hit4) (downCost.drop 14) 2 52048960 12169196 = false := by
  change scan (hit4) (19531953 :: downCost.drop 15) 2 52048960 12169196 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 15) 2 52048960 12169196
    (by decide) (by decide) down4Chunk111 down4Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk114 : scan (hit4) (downCost.drop 14) 1 32816526 31401630 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk115 : scan (hit4) (downCost.drop 13) 2 52048960 12169196 = false := by
  change scan (hit4) (19232434 :: downCost.drop 14) 2 52048960 12169196 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 14) 2 52048960 12169196
    (by decide) (by decide) down4Chunk113 down4Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk116 : scan (hit4) (downCost.drop 13) 1 33307979 30910177 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk117 : scan (hit4) (downCost.drop 12) 2 52048960 12169196 = false := by
  change scan (hit4) (18740981 :: downCost.drop 13) 2 52048960 12169196 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 13) 2 52048960 12169196
    (by decide) (by decide) down4Chunk115 down4Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk118 : scan (hit4) (downCost.drop 12) 1 33853315 30364841 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk119 : scan (hit4) (downCost.drop 11) 2 52048960 12169196 = false := by
  change scan (hit4) (18195645 :: downCost.drop 12) 2 52048960 12169196 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 12) 2 52048960 12169196
    (by decide) (by decide) down4Chunk117 down4Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk120 : scan (hit4) (downCost.drop 11) 1 34047721 30170435 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk121 : scan (hit4) (downCost.drop 10) 2 52048960 12169196 = false := by
  change scan (hit4) (18001239 :: downCost.drop 11) 2 52048960 12169196 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 11) 2 52048960 12169196
    (by decide) (by decide) down4Chunk119 down4Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk122 : scan (hit4) (downCost.drop 10) 1 35120972 29097184 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk123 : scan (hit4) (downCost.drop 9) 2 52048960 12169196 = false := by
  change scan (hit4) (16927988 :: downCost.drop 10) 2 52048960 12169196 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 10) 2 52048960 12169196
    (by decide) (by decide) down4Chunk121 down4Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk124 : scan (hit4) (downCost.drop 9) 1 35356908 28861248 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk125 : scan (hit4) (downCost.drop 8) 2 52048960 12169196 = false := by
  change scan (hit4) (16692052 :: downCost.drop 9) 2 52048960 12169196 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 9) 2 52048960 12169196
    (by decide) (by decide) down4Chunk123 down4Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk126 : scan (hit4) (downCost.drop 8) 1 35851285 28366871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk127 : scan (hit4) (downCost.drop 7) 2 52048960 12169196 = false := by
  change scan (hit4) (16197675 :: downCost.drop 8) 2 52048960 12169196 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 8) 2 52048960 12169196
    (by decide) (by decide) down4Chunk125 down4Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk128 : scan (hit4) (downCost.drop 7) 1 36110038 28108118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk129 : scan (hit4) (downCost.drop 6) 2 52048960 12169196 = false := by
  change scan (hit4) (15938922 :: downCost.drop 7) 2 52048960 12169196 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 7) 2 52048960 12169196
    (by decide) (by decide) down4Chunk127 down4Chunk128

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk130 : scan (hit4) (downCost.drop 6) 1 37834539 26383617 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk131 : scan (hit4) (downCost.drop 5) 2 52048960 12169196 = false := by
  change scan (hit4) (14214421 :: downCost.drop 6) 2 52048960 12169196 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 6) 2 52048960 12169196
    (by decide) (by decide) down4Chunk129 down4Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk132 : scan (hit4) (downCost.drop 4) 3 64218156 0 = false := by
  change scan (hit4) (12169196 :: downCost.drop 5) 3 64218156 0 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 5) 3 64218156 0
    (by decide) (by decide) down4Chunk110 down4Chunk131

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk133 : scan (hit4) (downCost.drop 15) 2 52808395 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk134 : scan (hit4) (downCost.drop 15) 1 33276442 30941714 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk135 : scan (hit4) (downCost.drop 14) 2 52808395 11409761 = false := by
  change scan (hit4) (19531953 :: downCost.drop 15) 2 52808395 11409761 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 15) 2 52808395 11409761
    (by decide) (by decide) down4Chunk133 down4Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk136 : scan (hit4) (downCost.drop 14) 1 33575961 30642195 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk137 : scan (hit4) (downCost.drop 13) 2 52808395 11409761 = false := by
  change scan (hit4) (19232434 :: downCost.drop 14) 2 52808395 11409761 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 14) 2 52808395 11409761
    (by decide) (by decide) down4Chunk135 down4Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk138 : scan (hit4) (downCost.drop 13) 1 34067414 30150742 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk139 : scan (hit4) (downCost.drop 12) 2 52808395 11409761 = false := by
  change scan (hit4) (18740981 :: downCost.drop 13) 2 52808395 11409761 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 13) 2 52808395 11409761
    (by decide) (by decide) down4Chunk137 down4Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk140 : scan (hit4) (downCost.drop 12) 1 34612750 29605406 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk141 : scan (hit4) (downCost.drop 11) 2 52808395 11409761 = false := by
  change scan (hit4) (18195645 :: downCost.drop 12) 2 52808395 11409761 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 12) 2 52808395 11409761
    (by decide) (by decide) down4Chunk139 down4Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk142 : scan (hit4) (downCost.drop 11) 1 34807156 29411000 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk143 : scan (hit4) (downCost.drop 10) 2 52808395 11409761 = false := by
  change scan (hit4) (18001239 :: downCost.drop 11) 2 52808395 11409761 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 11) 2 52808395 11409761
    (by decide) (by decide) down4Chunk141 down4Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk144 : scan (hit4) (downCost.drop 10) 1 35880407 28337749 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk145 : scan (hit4) (downCost.drop 9) 2 52808395 11409761 = false := by
  change scan (hit4) (16927988 :: downCost.drop 10) 2 52808395 11409761 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 10) 2 52808395 11409761
    (by decide) (by decide) down4Chunk143 down4Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk146 : scan (hit4) (downCost.drop 9) 1 36116343 28101813 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk147 : scan (hit4) (downCost.drop 8) 2 52808395 11409761 = false := by
  change scan (hit4) (16692052 :: downCost.drop 9) 2 52808395 11409761 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 9) 2 52808395 11409761
    (by decide) (by decide) down4Chunk145 down4Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk148 : scan (hit4) (downCost.drop 8) 1 36610720 27607436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk149 : scan (hit4) (downCost.drop 7) 2 52808395 11409761 = false := by
  change scan (hit4) (16197675 :: downCost.drop 8) 2 52808395 11409761 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 8) 2 52808395 11409761
    (by decide) (by decide) down4Chunk147 down4Chunk148

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk150 : scan (hit4) (downCost.drop 7) 1 36869473 27348683 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk151 : scan (hit4) (downCost.drop 6) 2 52808395 11409761 = false := by
  change scan (hit4) (15938922 :: downCost.drop 7) 2 52808395 11409761 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 7) 2 52808395 11409761
    (by decide) (by decide) down4Chunk149 down4Chunk150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk152 : scan (hit4) (downCost.drop 6) 1 38593974 25624182 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk153 : scan (hit4) (downCost.drop 5) 2 52808395 11409761 = false := by
  change scan (hit4) (14214421 :: downCost.drop 6) 2 52808395 11409761 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 6) 2 52808395 11409761
    (by decide) (by decide) down4Chunk151 down4Chunk152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk154 : scan (hit4) (downCost.drop 5) 1 40639199 23578957 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk155 : scan (hit4) (downCost.drop 4) 2 52808395 11409761 = false := by
  change scan (hit4) (12169196 :: downCost.drop 5) 2 52808395 11409761 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 5) 2 52808395 11409761
    (by decide) (by decide) down4Chunk153 down4Chunk154

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk156 : scan (hit4) (downCost.drop 3) 3 64218156 0 = false := by
  change scan (hit4) (11409761 :: downCost.drop 4) 3 64218156 0 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 4) 3 64218156 0
    (by decide) (by decide) down4Chunk132 down4Chunk155

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk157 : scan (hit4) (downCost.drop 15) 2 53203481 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk158 : scan (hit4) (downCost.drop 15) 1 33671528 30546628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk159 : scan (hit4) (downCost.drop 14) 2 53203481 11014675 = false := by
  change scan (hit4) (19531953 :: downCost.drop 15) 2 53203481 11014675 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 15) 2 53203481 11014675
    (by decide) (by decide) down4Chunk157 down4Chunk158

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk160 : scan (hit4) (downCost.drop 14) 1 33971047 30247109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk161 : scan (hit4) (downCost.drop 13) 2 53203481 11014675 = false := by
  change scan (hit4) (19232434 :: downCost.drop 14) 2 53203481 11014675 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 14) 2 53203481 11014675
    (by decide) (by decide) down4Chunk159 down4Chunk160

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk162 : scan (hit4) (downCost.drop 13) 1 34462500 29755656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk163 : scan (hit4) (downCost.drop 12) 2 53203481 11014675 = false := by
  change scan (hit4) (18740981 :: downCost.drop 13) 2 53203481 11014675 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 13) 2 53203481 11014675
    (by decide) (by decide) down4Chunk161 down4Chunk162

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk164 : scan (hit4) (downCost.drop 12) 1 35007836 29210320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk165 : scan (hit4) (downCost.drop 11) 2 53203481 11014675 = false := by
  change scan (hit4) (18195645 :: downCost.drop 12) 2 53203481 11014675 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 12) 2 53203481 11014675
    (by decide) (by decide) down4Chunk163 down4Chunk164

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk166 : scan (hit4) (downCost.drop 11) 1 35202242 29015914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk167 : scan (hit4) (downCost.drop 10) 2 53203481 11014675 = false := by
  change scan (hit4) (18001239 :: downCost.drop 11) 2 53203481 11014675 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 11) 2 53203481 11014675
    (by decide) (by decide) down4Chunk165 down4Chunk166

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk168 : scan (hit4) (downCost.drop 10) 1 36275493 27942663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk169 : scan (hit4) (downCost.drop 9) 2 53203481 11014675 = false := by
  change scan (hit4) (16927988 :: downCost.drop 10) 2 53203481 11014675 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 10) 2 53203481 11014675
    (by decide) (by decide) down4Chunk167 down4Chunk168

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk170 : scan (hit4) (downCost.drop 9) 1 36511429 27706727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk171 : scan (hit4) (downCost.drop 8) 2 53203481 11014675 = false := by
  change scan (hit4) (16692052 :: downCost.drop 9) 2 53203481 11014675 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 9) 2 53203481 11014675
    (by decide) (by decide) down4Chunk169 down4Chunk170

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk172 : scan (hit4) (downCost.drop 8) 1 37005806 27212350 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk173 : scan (hit4) (downCost.drop 7) 2 53203481 11014675 = false := by
  change scan (hit4) (16197675 :: downCost.drop 8) 2 53203481 11014675 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 8) 2 53203481 11014675
    (by decide) (by decide) down4Chunk171 down4Chunk172

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk174 : scan (hit4) (downCost.drop 7) 1 37264559 26953597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk175 : scan (hit4) (downCost.drop 6) 2 53203481 11014675 = false := by
  change scan (hit4) (15938922 :: downCost.drop 7) 2 53203481 11014675 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 7) 2 53203481 11014675
    (by decide) (by decide) down4Chunk173 down4Chunk174

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk176 : scan (hit4) (downCost.drop 6) 1 38989060 25229096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk177 : scan (hit4) (downCost.drop 5) 2 53203481 11014675 = false := by
  change scan (hit4) (14214421 :: downCost.drop 6) 2 53203481 11014675 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 6) 2 53203481 11014675
    (by decide) (by decide) down4Chunk175 down4Chunk176

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk178 : scan (hit4) (downCost.drop 5) 1 41034285 23183871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk179 : scan (hit4) (downCost.drop 4) 2 53203481 11014675 = false := by
  change scan (hit4) (12169196 :: downCost.drop 5) 2 53203481 11014675 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 5) 2 53203481 11014675
    (by decide) (by decide) down4Chunk177 down4Chunk178

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk180 : scan (hit4) (downCost.drop 4) 1 41793720 22424436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk181 : scan (hit4) (downCost.drop 3) 2 53203481 11014675 = false := by
  change scan (hit4) (11409761 :: downCost.drop 4) 2 53203481 11014675 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 4) 2 53203481 11014675
    (by decide) (by decide) down4Chunk179 down4Chunk180

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk182 : scan (hit4) (downCost.drop 2) 3 64218156 0 = false := by
  change scan (hit4) (11014675 :: downCost.drop 3) 3 64218156 0 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 3) 3 64218156 0
    (by decide) (by decide) down4Chunk156 down4Chunk181

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk183 : scan (hit4) (downCost.drop 15) 2 54025302 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk184 : scan (hit4) (downCost.drop 15) 1 34493349 29724807 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk185 : scan (hit4) (downCost.drop 14) 2 54025302 10192854 = false := by
  change scan (hit4) (19531953 :: downCost.drop 15) 2 54025302 10192854 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 15) 2 54025302 10192854
    (by decide) (by decide) down4Chunk183 down4Chunk184

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk186 : scan (hit4) (downCost.drop 14) 1 34792868 29425288 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk187 : scan (hit4) (downCost.drop 13) 2 54025302 10192854 = false := by
  change scan (hit4) (19232434 :: downCost.drop 14) 2 54025302 10192854 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 14) 2 54025302 10192854
    (by decide) (by decide) down4Chunk185 down4Chunk186

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk188 : scan (hit4) (downCost.drop 13) 1 35284321 28933835 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk189 : scan (hit4) (downCost.drop 12) 2 54025302 10192854 = false := by
  change scan (hit4) (18740981 :: downCost.drop 13) 2 54025302 10192854 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 13) 2 54025302 10192854
    (by decide) (by decide) down4Chunk187 down4Chunk188

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk190 : scan (hit4) (downCost.drop 12) 1 35829657 28388499 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk191 : scan (hit4) (downCost.drop 11) 2 54025302 10192854 = false := by
  change scan (hit4) (18195645 :: downCost.drop 12) 2 54025302 10192854 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 12) 2 54025302 10192854
    (by decide) (by decide) down4Chunk189 down4Chunk190

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk192 : scan (hit4) (downCost.drop 11) 1 36024063 28194093 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk193 : scan (hit4) (downCost.drop 10) 2 54025302 10192854 = false := by
  change scan (hit4) (18001239 :: downCost.drop 11) 2 54025302 10192854 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 11) 2 54025302 10192854
    (by decide) (by decide) down4Chunk191 down4Chunk192

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk194 : scan (hit4) (downCost.drop 10) 1 37097314 27120842 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk195 : scan (hit4) (downCost.drop 9) 2 54025302 10192854 = false := by
  change scan (hit4) (16927988 :: downCost.drop 10) 2 54025302 10192854 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 10) 2 54025302 10192854
    (by decide) (by decide) down4Chunk193 down4Chunk194

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk196 : scan (hit4) (downCost.drop 9) 1 37333250 26884906 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk197 : scan (hit4) (downCost.drop 8) 2 54025302 10192854 = false := by
  change scan (hit4) (16692052 :: downCost.drop 9) 2 54025302 10192854 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 9) 2 54025302 10192854
    (by decide) (by decide) down4Chunk195 down4Chunk196

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk198 : scan (hit4) (downCost.drop 8) 1 37827627 26390529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk199 : scan (hit4) (downCost.drop 7) 2 54025302 10192854 = false := by
  change scan (hit4) (16197675 :: downCost.drop 8) 2 54025302 10192854 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 8) 2 54025302 10192854
    (by decide) (by decide) down4Chunk197 down4Chunk198

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk200 : scan (hit4) (downCost.drop 7) 1 38086380 26131776 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk201 : scan (hit4) (downCost.drop 6) 2 54025302 10192854 = false := by
  change scan (hit4) (15938922 :: downCost.drop 7) 2 54025302 10192854 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 7) 2 54025302 10192854
    (by decide) (by decide) down4Chunk199 down4Chunk200

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk202 : scan (hit4) (downCost.drop 6) 1 39810881 24407275 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk203 : scan (hit4) (downCost.drop 5) 2 54025302 10192854 = false := by
  change scan (hit4) (14214421 :: downCost.drop 6) 2 54025302 10192854 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 6) 2 54025302 10192854
    (by decide) (by decide) down4Chunk201 down4Chunk202

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk204 : scan (hit4) (downCost.drop 5) 1 41856106 22362050 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk205 : scan (hit4) (downCost.drop 4) 2 54025302 10192854 = false := by
  change scan (hit4) (12169196 :: downCost.drop 5) 2 54025302 10192854 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 5) 2 54025302 10192854
    (by decide) (by decide) down4Chunk203 down4Chunk204

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk206 : scan (hit4) (downCost.drop 4) 1 42615541 21602615 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk207 : scan (hit4) (downCost.drop 3) 2 54025302 10192854 = false := by
  change scan (hit4) (11409761 :: downCost.drop 4) 2 54025302 10192854 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 4) 2 54025302 10192854
    (by decide) (by decide) down4Chunk205 down4Chunk206

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk208 : scan (hit4) (downCost.drop 3) 1 43010627 21207529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk209 : scan (hit4) (downCost.drop 2) 2 54025302 10192854 = false := by
  change scan (hit4) (11014675 :: downCost.drop 3) 2 54025302 10192854 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 3) 2 54025302 10192854
    (by decide) (by decide) down4Chunk207 down4Chunk208

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk210 : scan (hit4) (downCost.drop 1) 3 64218156 0 = false := by
  change scan (hit4) (10192854 :: downCost.drop 2) 3 64218156 0 = false
  exact scan_reassemble (hit4) 10192854 (downCost.drop 2) 3 64218156 0
    (by decide) (by decide) down4Chunk182 down4Chunk209

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk211 : scan (hit4) (downCost.drop 15) 2 55339940 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk212 : scan (hit4) (downCost.drop 15) 1 35807987 28410169 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk213 : scan (hit4) (downCost.drop 14) 2 55339940 8878216 = false := by
  change scan (hit4) (19531953 :: downCost.drop 15) 2 55339940 8878216 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 15) 2 55339940 8878216
    (by decide) (by decide) down4Chunk211 down4Chunk212

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk214 : scan (hit4) (downCost.drop 14) 1 36107506 28110650 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk215 : scan (hit4) (downCost.drop 13) 2 55339940 8878216 = false := by
  change scan (hit4) (19232434 :: downCost.drop 14) 2 55339940 8878216 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 14) 2 55339940 8878216
    (by decide) (by decide) down4Chunk213 down4Chunk214

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk216 : scan (hit4) (downCost.drop 13) 1 36598959 27619197 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk217 : scan (hit4) (downCost.drop 12) 2 55339940 8878216 = false := by
  change scan (hit4) (18740981 :: downCost.drop 13) 2 55339940 8878216 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 13) 2 55339940 8878216
    (by decide) (by decide) down4Chunk215 down4Chunk216

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk218 : scan (hit4) (downCost.drop 12) 1 37144295 27073861 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk219 : scan (hit4) (downCost.drop 11) 2 55339940 8878216 = false := by
  change scan (hit4) (18195645 :: downCost.drop 12) 2 55339940 8878216 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 12) 2 55339940 8878216
    (by decide) (by decide) down4Chunk217 down4Chunk218

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk220 : scan (hit4) (downCost.drop 11) 1 37338701 26879455 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk221 : scan (hit4) (downCost.drop 10) 2 55339940 8878216 = false := by
  change scan (hit4) (18001239 :: downCost.drop 11) 2 55339940 8878216 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 11) 2 55339940 8878216
    (by decide) (by decide) down4Chunk219 down4Chunk220

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk222 : scan (hit4) (downCost.drop 10) 1 38411952 25806204 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk223 : scan (hit4) (downCost.drop 9) 2 55339940 8878216 = false := by
  change scan (hit4) (16927988 :: downCost.drop 10) 2 55339940 8878216 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 10) 2 55339940 8878216
    (by decide) (by decide) down4Chunk221 down4Chunk222

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk224 : scan (hit4) (downCost.drop 9) 1 38647888 25570268 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk225 : scan (hit4) (downCost.drop 8) 2 55339940 8878216 = false := by
  change scan (hit4) (16692052 :: downCost.drop 9) 2 55339940 8878216 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 9) 2 55339940 8878216
    (by decide) (by decide) down4Chunk223 down4Chunk224

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk226 : scan (hit4) (downCost.drop 8) 1 39142265 25075891 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk227 : scan (hit4) (downCost.drop 7) 2 55339940 8878216 = false := by
  change scan (hit4) (16197675 :: downCost.drop 8) 2 55339940 8878216 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 8) 2 55339940 8878216
    (by decide) (by decide) down4Chunk225 down4Chunk226

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk228 : scan (hit4) (downCost.drop 7) 1 39401018 24817138 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk229 : scan (hit4) (downCost.drop 6) 2 55339940 8878216 = false := by
  change scan (hit4) (15938922 :: downCost.drop 7) 2 55339940 8878216 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 7) 2 55339940 8878216
    (by decide) (by decide) down4Chunk227 down4Chunk228

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk230 : scan (hit4) (downCost.drop 6) 1 41125519 23092637 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk231 : scan (hit4) (downCost.drop 5) 2 55339940 8878216 = false := by
  change scan (hit4) (14214421 :: downCost.drop 6) 2 55339940 8878216 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 6) 2 55339940 8878216
    (by decide) (by decide) down4Chunk229 down4Chunk230

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk232 : scan (hit4) (downCost.drop 5) 1 43170744 21047412 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk233 : scan (hit4) (downCost.drop 4) 2 55339940 8878216 = false := by
  change scan (hit4) (12169196 :: downCost.drop 5) 2 55339940 8878216 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 5) 2 55339940 8878216
    (by decide) (by decide) down4Chunk231 down4Chunk232

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk234 : scan (hit4) (downCost.drop 4) 1 43930179 20287977 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk235 : scan (hit4) (downCost.drop 3) 2 55339940 8878216 = false := by
  change scan (hit4) (11409761 :: downCost.drop 4) 2 55339940 8878216 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 4) 2 55339940 8878216
    (by decide) (by decide) down4Chunk233 down4Chunk234

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk236 : scan (hit4) (downCost.drop 3) 1 44325265 19892891 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk237 : scan (hit4) (downCost.drop 2) 2 55339940 8878216 = false := by
  change scan (hit4) (11014675 :: downCost.drop 3) 2 55339940 8878216 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 3) 2 55339940 8878216
    (by decide) (by decide) down4Chunk235 down4Chunk236

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk238 : scan (hit4) (downCost.drop 2) 1 45147086 19071070 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk239 : scan (hit4) (downCost.drop 1) 2 55339940 8878216 = false := by
  change scan (hit4) (10192854 :: downCost.drop 2) 2 55339940 8878216 = false
  exact scan_reassemble (hit4) 10192854 (downCost.drop 2) 2 55339940 8878216
    (by decide) (by decide) down4Chunk237 down4Chunk238

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan (hit4) (downCost.drop 0) 3 64218156 0 = false := by
  change scan (hit4) (8878216 :: downCost.drop 1) 3 64218156 0 = false
  exact scan_reassemble (hit4) 8878216 (downCost.drop 1) 3 64218156 0
    (by decide) (by decide) down4Chunk210 down4Chunk239

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 247478876 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 247478876 82268805 3 4 30085745 18050649 downCost upCost queries hit4 downOrder upOrder qBound
  · exact floor ([8878216,10192854,11014675] : List ℕ).toFinset downCost.toFinset 3 11014675 30085745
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1.H3 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1.H3 := SparseExchangePoints.answer
