import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1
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



private def downCost : List ℕ := [11014675,11409761,12169196,14214421,15938922,16197675,16692052,16927988,18001239,18195645,18740981,19232434,19531953,19941697,20307062,20419567,20917831,21005438,21246169,21389316,21793888,21885093,21927087,22004290,22039667,22104380,22211826,22275509,22310960,22354926,22367370,22389289,22415561,22422763,22440375,22452920,22459007,22461478,22465443,22469404,22470305,22472086,22472709,22472904,22473133,22473191,22473242]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 255189549+91831934 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 30310015 then (if q < 26169601 then (if q < 24135239 then (if q < 23209315 then (if q < 22944462 then (if q < 22601232 then (if q < 22508290 then (if q < 22489589 then (q == 22482052) else (q == 22489589)) else (if q < 22579519 then (q == 22508290) else (q == 22579519))) else (if q < 22687322 then (if q < 22619933 then (q == 22601232) else (q == 22619933)) else (if q < 22755020 then (q == 22687322) else (if q < 22844372 then (q == 22755020) else (q == 22844372))))) else (if q < 23011568 then (if q < 22952175 then (if q < 22949565 then (q == 22944462) else (q == 22949565)) else (if q < 22953074 then (q == 22952175) else (q == 22953074))) else (if q < 23120270 then (if q < 23073404 then (q == 23011568) else (q == 23073404)) else (if q < 23122273 then (q == 23120270) else (if q < 23206705 then (q == 23122273) else (q == 23206705)))))) else (if q < 23699710 then (if q < 23406545 then (if q < 23350734 then (if q < 23286604 then (q == 23209315) else (q == 23286604)) else (if q < 23363446 then (q == 23350734) else (q == 23363446))) else (if q < 23502555 then (if q < 23501977 then (q == 23406545) else (q == 23501977)) else (if q < 23573741 then (q == 23502555) else (if q < 23591907 then (q == 23573741) else (q == 23591907))))) else (if q < 23937506 then (if q < 23796073 then (if q < 23767408 then (q == 23699710) else (q == 23767408)) else (if q < 23839389 then (q == 23796073) else (if q < 23869808 then (q == 23839389) else (q == 23869808)))) else (if q < 23956850 then (if q < 23956207 then (q == 23937506) else (q == 23956207)) else (if q < 24132051 then (q == 23956850) else (if q < 24134661 then (q == 24132051) else (q == 24134661))))))) else (if q < 25145017 then (if q < 24702843 then (if q < 24475281 then (if q < 24286482 then (if q < 24154080 then (q == 24135239) else (q == 24154080)) else (if q < 24397482 then (q == 24286482) else (q == 24397482))) else (if q < 24514943 then (if q < 24478222 then (q == 24475281) else (q == 24478222)) else (if q < 24586924 then (q == 24514943) else (if q < 24685041 then (q == 24586924) else (q == 24685041))))) else (if q < 24949894 then (if q < 24811363 then (if q < 24703742 then (q == 24702843) else (q == 24703742)) else (if q < 24882196 then (q == 24811363) else (q == 24882196))) else (if q < 24978559 then (if q < 24968631 then (q == 24949894) else (q == 24968631)) else (if q < 25033374 then (q == 24978559) else (if q < 25035984 then (q == 25033374) else (q == 25035984)))))) else (if q < 25579968 then (if q < 25317725 then (if q < 25157213 then (if q < 25147627 then (q == 25145017) else (q == 25147627)) else (if q < 25253595 then (q == 25157213) else (q == 25253595))) else (if q < 25468968 then (if q < 25401258 then (q == 25317725) else (q == 25401258)) else (if q < 25487669 then (q == 25468968) else (if q < 25558898 then (q == 25487669) else (q == 25558898))))) else (if q < 25811688 then (if q < 25718133 then (if q < 25697429 then (q == 25579968) else (q == 25697429)) else (if q < 25734399 then (q == 25718133) else (if q < 25783519 then (q == 25734399) else (q == 25783519)))) else (if q < 25923198 then (if q < 25885329 then (q == 25811688) else (q == 25885329)) else (if q < 26045762 then (q == 25923198) else (if q < 26150760 then (q == 26045762) else (q == 26150760)))))))) else (if q < 28080781 then (if q < 27044903 then (if q < 26562031 then (if q < 26330113 then (if q < 26218470 then (if q < 26215860 then (q == 26169601) else (q == 26215860)) else (if q < 26327503 then (q == 26218470) else (q == 26327503))) else (if q < 26465668 then (if q < 26416548 then (q == 26330113) else (q == 26416548)) else (if q < 26481291 then (q == 26465668) else (if q < 26481934 then (q == 26481291) else (q == 26481934))))) else (if q < 26898295 then (if q < 26669834 then (if q < 26583744 then (q == 26562031) else (q == 26583744)) else (if q < 26670733 then (q == 26669834) else (q == 26670733))) else (if q < 26935586 then (if q < 26916885 then (q == 26898295) else (q == 26916885)) else (if q < 26966005 then (q == 26935586) else (if q < 26994174 then (q == 26966005) else (q == 26994174)))))) else (if q < 27574419 then (if q < 27228826 then (if q < 27164083 then (if q < 27052440 then (q == 27044903) else (q == 27052440)) else (if q < 27228248 then (q == 27164083) else (q == 27228248))) else (if q < 27333246 then (if q < 27231436 then (q == 27228826) else (q == 27231436)) else (if q < 27485067 then (q == 27333246) else (if q < 27493679 then (q == 27485067) else (q == 27493679))))) else (if q < 27685124 then (if q < 27664420 then (if q < 27663777 then (q == 27574419) else (q == 27663777)) else (if q < 27682222 then (q == 27664420) else (if q < 27683121 then (q == 27682222) else (q == 27683121)))) else (if q < 27913585 then (if q < 27852320 then (q == 27685124) else (q == 27852320)) else (if q < 28012753 then (q == 27913585) else (if q < 28064828 then (q == 28012753) else (q == 28064828))))))) else (if q < 29195239 then (if q < 28667553 then (if q < 28411312 then (if q < 28136592 then (if q < 28117751 then (q == 28080781) else (q == 28117751)) else (if q < 28241214 then (q == 28136592) else (q == 28241214))) else (if q < 28432659 then (if q < 28413922 then (q == 28411312) else (q == 28413922)) else (if q < 28497455 then (q == 28432659) else (if q < 28500357 then (q == 28497455) else (q == 28500357))))) else (if q < 28697512 then (if q < 28694685 then (if q < 28676165 then (q == 28667553) else (q == 28676165)) else (if q < 28694902 then (q == 28694685) else (q == 28694902))) else (if q < 28865286 then (if q < 28864708 then (q == 28697512) else (q == 28864708)) else (if q < 29127529 then (q == 28865286) else (if q < 29130139 then (q == 29127529) else (q == 29130139)))))) else (if q < 29766031 then (if q < 29445047 then (if q < 29300237 then (if q < 29247892 then (q == 29195239) else (q == 29247892)) else (if q < 29423700 then (q == 29300237) else (q == 29423700))) else (if q < 29512745 then (if q < 29460670 then (q == 29445047) else (q == 29460670)) else (if q < 29541410 then (q == 29512745) else (if q < 29679941 then (q == 29541410) else (q == 29679941))))) else (if q < 30047772 then (if q < 29877674 then (if q < 29877171 then (q == 29766031) else (q == 29877171)) else (if q < 29880576 then (q == 29877674) else (if q < 30031819 then (q == 29880576) else (q == 30031819)))) else (if q < 30142819 then (if q < 30099503 then (q == 30047772) else (q == 30099503)) else (if q < 30208205 then (q == 30142819) else (if q < 30260280 then (q == 30208205) else (q == 30260280))))))))) else (if q < 37706820 then (if q < 33427559 then (if q < 31557025 then (if q < 30948517 then (if q < 30643156 then (if q < 30448180 then (if q < 30312625 then (q == 30310015) else (q == 30312625)) else (if q < 30464446 then (q == 30448180) else (q == 30464446))) else (if q < 30781321 then (if q < 30778711 then (q == 30643156) else (q == 30778711)) else (if q < 30890354 then (q == 30781321) else (if q < 30892964 then (q == 30890354) else (q == 30892964))))) else (if q < 31213948 then (if q < 31146595 then (if q < 31060160 then (q == 30948517) else (q == 31060160)) else (if q < 31211338 then (q == 31146595) else (q == 31211338))) else (if q < 31390691 then (if q < 31281989 then (q == 31213948) else (q == 31281989)) else (if q < 31479736 then (q == 31390691) else (if q < 31528856 then (q == 31479736) else (q == 31528856)))))) else (if q < 32396434 then (if q < 31961483 then (if q < 31791099 then (if q < 31646932 then (q == 31557025) else (q == 31646932)) else (if q < 31896097 then (q == 31791099) else (q == 31896097))) else (if q < 32226628 then (if q < 32223726 then (q == 31961483) else (q == 32223726)) else (if q < 32227271 then (q == 32226628) else (if q < 32393824 then (q == 32227271) else (q == 32393824))))) else (if q < 32976773 then (if q < 32643632 then (if q < 32415171 then (q == 32396434) else (q == 32415171)) else (if q < 32973264 then (q == 32643632) else (if q < 32974163 then (q == 32973264) else (q == 32974163)))) else (if q < 33230404 then (if q < 33143969 then (q == 32976773) else (q == 33143969)) else (if q < 33239016 then (q == 33230404) else (if q < 33406212 then (q == 33239016) else (q == 33406212))))))) else (if q < 35511368 then (if q < 34440022 then (if q < 33986551 then (if q < 33863088 then (if q < 33758090 then (q == 33427559) else (q == 33758090)) else (if q < 33985652 then (q == 33863088) else (q == 33985652))) else (if q < 34190717 then (if q < 34155750 then (q == 33986551) else (q == 34155750)) else (if q < 34242792 then (q == 34190717) else (if q < 34421181 then (q == 34242792) else (q == 34421181))))) else (if q < 35168138 then (if q < 34872866 then (if q < 34610623 then (q == 34440022) else (q == 34610623)) else (if q < 34875476 then (q == 34872866) else (q == 34875476))) else (if q < 35206007 then (if q < 35168716 then (q == 35168138) else (q == 35168716)) else (if q < 35373203 then (q == 35206007) else (if q < 35433569 then (q == 35373203) else (q == 35433569)))))) else (if q < 36351202 then (if q < 35952643 then (if q < 35623011 then (if q < 35603667 then (q == 35511368) else (q == 35603667)) else (if q < 35844840 then (q == 35623011) else (q == 35844840))) else (if q < 36069461 then (if q < 35953542 then (q == 35952643) else (q == 35953542)) else (if q < 36181104 then (q == 36069461) else (if q < 36209783 then (q == 36181104) else (q == 36209783))))) else (if q < 37135129 then (if q < 36767876 then (if q < 36616055 then (q == 36351202) else (q == 36616055)) else (if q < 36956675 then (q == 36767876) else (if q < 36959285 then (q == 36956675) else (q == 36959285)))) else (if q < 37363590 then (if q < 37251947 then (q == 37135129) else (q == 37251947)) else (if q < 37400560 then (q == 37363590) else (if q < 37517378 then (q == 37400560) else (q == 37517378)))))))) else (if q < 42426778 then (if q < 40166518 then (if q < 39048840 then (if q < 38148095 then (if q < 37969063 then (if q < 37950362 then (q == 37706820) else (q == 37950362)) else (if q < 38036452 then (q == 37969063) else (q == 38036452))) else (if q < 38583046 then (if q < 38264913 then (q == 38148095) else (q == 38264913)) else (if q < 38699864 then (q == 38583046) else (if q < 38718601 then (q == 38699864) else (q == 38718601))))) else (if q < 39447399 then (if q < 39218938 then (if q < 39151228 then (q == 39048840) else (q == 39151228)) else (if q < 39330581 then (q == 39218938) else (q == 39330581))) else (if q < 39730989 then (if q < 39484369 then (q == 39447399) else (q == 39484369)) else (if q < 39936054 then (q == 39730989) else (if q < 40163616 then (q == 39936054) else (q == 40163616)))))) else (if q < 41244292 then (if q < 40494147 then (if q < 40231904 then (if q < 40231326 then (q == 40166518) else (q == 40231326)) else (if q < 40333714 then (q == 40231904) else (q == 40333714))) else (if q < 40666855 then (if q < 40496757 then (q == 40494147) else (q == 40496757)) else (if q < 40914053 then (q == 40666855) else (if q < 41178906 then (q == 40914053) else (q == 41178906))))) else (if q < 41697980 then (if q < 41414390 then (if q < 41346102 then (q == 41244292) else (q == 41346102)) else (if q < 41676633 then (q == 41414390) else (if q < 41679243 then (q == 41676633) else (q == 41679243)))) else (if q < 41926441 then (if q < 41814798 then (q == 41697980) else (q == 41814798)) else (if q < 42130607 then (q == 41926441) else (if q < 42247425 then (q == 42130607) else (q == 42247425))))))) else (if q < 46242094 then (if q < 44214416 then (if q < 43313093 then (if q < 43145897 then (if q < 42513213 then (q == 42426778) else (q == 42513213)) else (if q < 43262715 then (q == 43145897) else (q == 43262715))) else (if q < 43781789 then (if q < 43429911 then (q == 43313093) else (q == 43429911)) else (if q < 43893432 then (q == 43781789) else (if q < 44010250 then (q == 43893432) else (q == 44010250))))) else (if q < 45229706 then (if q < 44896565 then (if q < 44794177 then (q == 44214416) else (q == 44794177)) else (if q < 45226804 then (q == 44896565) else (q == 45226804))) else (if q < 45908953 then (if q < 45396902 then (q == 45229706) else (q == 45396902)) else (if q < 45977241 then (q == 45908953) else (if q < 46239484 then (q == 45977241) else (q == 46239484)))))) else (if q < 50972141 then (if q < 47992762 then (if q < 46989629 then (if q < 46409290 then (q == 46242094) else (q == 46409290)) else (if q < 47875944 then (q == 46989629) else (q == 47875944))) else (if q < 49616523 then (if q < 48434037 then (q == 47992762) else (q == 48434037)) else (if q < 49959753 then (q == 49616523) else (if q < 50517846 then (q == 49959753) else (q == 50517846))))) else (if q < 54179374 then (if q < 51700332 then (if q < 51530234 then (q == 50972141) else (q == 51530234)) else (if q < 52712720 then (q == 51700332) else (if q < 53497225 then (q == 52712720) else (q == 53497225)))) else (if q < 56263183 then (if q < 54679711 then (q == 54179374) else (q == 54679711)) else (if q < 57275571 then (q == 56263183) else (if q < 59242562 then (q == 57275571) else (q == 59242562))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 255189549 22424436 hit5) (upCost.drop 0) 5 69407498 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 13) 2 59242562 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 13) 1 39710609 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 12) 2 59242562 0 = false := by
  change scan (hit5) (19531953 :: downCost.drop 13) 2 59242562 0 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 13) 2 59242562 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 12) 1 40010128 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 11) 2 59242562 0 = false := by
  change scan (hit5) (19232434 :: downCost.drop 12) 2 59242562 0 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 12) 2 59242562 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 11) 1 40501581 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 10) 2 59242562 0 = false := by
  change scan (hit5) (18740981 :: downCost.drop 11) 2 59242562 0 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 11) 2 59242562 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 10) 1 41046917 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 9) 2 59242562 0 = false := by
  change scan (hit5) (18195645 :: downCost.drop 10) 2 59242562 0 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 10) 2 59242562 0
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 9) 1 41241323 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 8) 2 59242562 0 = false := by
  change scan (hit5) (18001239 :: downCost.drop 9) 2 59242562 0 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 9) 2 59242562 0
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 8) 1 42314574 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 7) 2 59242562 0 = false := by
  change scan (hit5) (16927988 :: downCost.drop 8) 2 59242562 0 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 8) 2 59242562 0
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 7) 1 42550510 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 6) 2 59242562 0 = false := by
  change scan (hit5) (16692052 :: downCost.drop 7) 2 59242562 0 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 7) 2 59242562 0
    (by decide) (by decide) down5Chunk12 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 6) 1 43044887 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 5) 2 59242562 0 = false := by
  change scan (hit5) (16197675 :: downCost.drop 6) 2 59242562 0 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 6) 2 59242562 0
    (by decide) (by decide) down5Chunk14 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 5) 1 43303640 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 4) 2 59242562 0 = false := by
  change scan (hit5) (15938922 :: downCost.drop 5) 2 59242562 0 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 5) 2 59242562 0
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 4) 1 45028141 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 3) 2 59242562 0 = false := by
  change scan (hit5) (14214421 :: downCost.drop 4) 2 59242562 0 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 4) 2 59242562 0
    (by decide) (by decide) down5Chunk18 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 3) 1 47073366 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 2) 2 59242562 0 = false := by
  change scan (hit5) (12169196 :: downCost.drop 3) 2 59242562 0 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 3) 2 59242562 0
    (by decide) (by decide) down5Chunk20 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 2) 1 47832801 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 1) 2 59242562 0 = false := by
  change scan (hit5) (11409761 :: downCost.drop 2) 2 59242562 0 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 2) 2 59242562 0
    (by decide) (by decide) down5Chunk22 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 1) 1 48227887 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 2 59242562 0 = false := by
  change scan (hit5) (11014675 :: downCost.drop 1) 2 59242562 0 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 1) 2 59242562 0
    (by decide) (by decide) down5Chunk24 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 255189549 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 255189549 91831934 2 5 22424436 32589372 downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([11014675,11409761] : List ℕ).toFinset downCost.toFinset 2 11409761 22424436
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := SparseExchangePoints.answer
