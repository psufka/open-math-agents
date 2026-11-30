import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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



private def downCost : List ℕ := [0,656109,2538458,4296292,5935227,8417408,8878216,10192854,11014675,11409761,12169196,14214421,15938922,16197675,16692052,16927988,18001239,18195645,18740981,19232434,19531953,19941697,20307062,20419567,20917831,21005438,21246169,21389316,21793888,21885093,21927087,22004290,22039667,22104380,22211826,22275509,22310960,22354926,22367370,22389289,22415561,22422763,22440375,22452920,22459007,22461478,22465443,22469404,22470305,22472086,22472709,22472904,22473133,22473191,22473242]
private def upCost : List ℕ := [2057329,3505246,4252781,8235293,14538723,16505714,17518102,19601911,27541801,31268072,37936445,39341263,42224260,46736382,53114776,58180409,63496485,67183676,72935269,81029235,85264088,94122302,105950351,108419965,121306536,123993936,132282514,138000373,146872428,159268018,165714979,169002032,175705131,196873300,211898142,219693617,235866323,244249890,257205767,284527650,289268889,334452447,350551855,378586923,396149027,414281686,420454805,439367244,472225897,492764328,513935738,521135758,543171188,565869837,581377226,589244881,638077506,680956732,689777063,707666310,735129395,763360027,772943249,832296244,852799549,884243361,927477187,983672343,1030394197,1091062896,1141455514,1180357871,1220227359,1247352158,1302931448,1345798233,1374948134]
private def queries : List ℕ := [293145297,293784923,293951818,296209826,296391046,296967323,297117031,297440133,297852077,298297341,298446465,300821654]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem downOrder : downCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem upOrder : upCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem qBound : ∀ q ∈ queries, q ≤ 239061468+61760186 := by decide +kernel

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
private def hit4 (q : ℕ) : Bool := (if q < 15811299 then (if q < 11633196 then (if q < 9633990 then (if q < 8490103 then (if q < 8021040 then (if q < 7697938 then (if q < 7579455 then (if q < 7540271 then (if q < 7501560 then (q == 7491027) else (if q < 7538268 then (q == 7501560) else (q == 7538268))) else (if q < 7548230 then (q == 7540271) else (if q < 7571939 then (q == 7548230) else (q == 7571939)))) else (if q < 7650684 then (if q < 7608592 then (q == 7579455) else (if q < 7628958 then (q == 7608592) else (q == 7628958))) else (if q < 7676290 then (q == 7650684) else (if q < 7683582 then (q == 7676290) else (q == 7683582))))) else (if q < 7865860 then (if q < 7756187 then (if q < 7719488 then (q == 7697938) else (if q < 7721491 then (q == 7719488) else (q == 7721491))) else (if q < 7758797 then (q == 7756187) else (if q < 7830421 then (q == 7758797) else (q == 7830421)))) else (if q < 7939123 then (if q < 7866503 then (q == 7865860) else (if q < 7873520 then (q == 7866503) else (q == 7873520))) else (if q < 8014984 then (if q < 7991739 then (q == 7939123) else (q == 7991739)) else (if q < 8015627 then (q == 8014984) else (q == 8015627)))))) else (if q < 8270354 then (if q < 8172959 then (if q < 8094747 then (if q < 8044121 then (q == 8021040) else (if q < 8067304 then (q == 8044121) else (q == 8067304))) else (if q < 8168131 then (q == 8094747) else (if q < 8170741 then (q == 8168131) else (q == 8170741)))) else (if q < 8211565 then (if q < 8195364 then (q == 8172959) else (if q < 8202656 then (q == 8195364) else (q == 8202656))) else (if q < 8217012 then (q == 8211565) else (if q < 8261642 then (q == 8217012) else (q == 8261642))))) else (if q < 8323208 then (if q < 8297768 then (if q < 8287806 then (q == 8270354) else (if q < 8295765 then (q == 8287806) else (q == 8295765))) else (if q < 8306364 then (q == 8297768) else (if q < 8319474 then (q == 8306364) else (q == 8319474)))) else (if q < 8432984 then (if q < 8378460 then (q == 8323208) else (if q < 8423825 then (q == 8378460) else (q == 8423825))) else (if q < 8447476 then (if q < 8445473 then (q == 8432984) else (q == 8445473)) else (if q < 8469026 then (q == 8447476) else (q == 8469026))))))) else (if q < 9045303 then (if q < 8770578 then (if q < 8733879 then (if q < 8613395 then (if q < 8540114 then (q == 8490103) else (if q < 8552659 then (q == 8540114) else (q == 8552659))) else (if q < 8616005 then (q == 8613395) else (if q < 8621055 then (q == 8616005) else (q == 8621055)))) else (if q < 8762519 then (if q < 8749236 then (q == 8733879) else (if q < 8757724 then (q == 8749236) else (q == 8757724))) else (if q < 8765129 then (q == 8762519) else (if q < 8768575 then (q == 8765129) else (q == 8768575))))) else (if q < 8942256 then (if q < 8898944 then (if q < 8842282 then (q == 8770578) else (if q < 8878248 then (q == 8842282) else (q == 8878248))) else (if q < 8909980 then (q == 8898944) else (if q < 8938944 then (q == 8909980) else (q == 8938944)))) else (if q < 8959100 then (if q < 8944866 then (q == 8942256) else (if q < 8952058 then (q == 8944866) else (q == 8952058))) else (if q < 9017889 then (if q < 9009177 then (q == 8959100) else (q == 9009177)) else (if q < 9027372 then (q == 9017889) else (q == 9027372)))))) else (if q < 9387040 then (if q < 9182522 then (if q < 9076875 then (if q < 9053899 then (q == 9045303) else (if q < 9056509 then (q == 9053899) else (q == 9056509))) else (if q < 9125995 then (q == 9076875) else (if q < 9180519 then (q == 9125995) else (q == 9180519)))) else (if q < 9222046 then (if q < 9195011 then (q == 9182522) else (if q < 9205789 then (q == 9195011) else (q == 9205789))) else (if q < 9300194 then (if q < 9278338 then (q == 9222046) else (q == 9278338)) else (if q < 9310156 then (q == 9300194) else (q == 9310156))))) else (if q < 9515221 then (if q < 9459864 then (if q < 9396557 then (q == 9387040) else (if q < 9397322 then (q == 9396557) else (q == 9397322))) else (if q < 9481414 then (q == 9459864) else (if q < 9505259 then (q == 9481414) else (q == 9505259)))) else (if q < 9546446 then (if q < 9518113 then (q == 9515221) else (if q < 9538930 then (q == 9518113) else (q == 9538930))) else (if q < 9625783 then (if q < 9577777 then (q == 9546446) else (q == 9577777)) else (if q < 9627786 then (q == 9625783) else (q == 9627786)))))))) else (if q < 10636468 then (if q < 10154054 then (if q < 9782966 then (if q < 9692401 then (if q < 9657515 then (if q < 9643281 then (q == 9633990) else (if q < 9650573 then (q == 9643281) else (q == 9650573))) else (if q < 9664929 then (q == 9657515) else (if q < 9686479 then (q == 9664929) else (q == 9686479)))) else (if q < 9767391 then (if q < 9720570 then (q == 9692401) else (if q < 9735723 then (q == 9720570) else (q == 9735723))) else (if q < 9774907 then (q == 9767391) else (if q < 9776910 then (q == 9774907) else (q == 9776910))))) else (if q < 9954644 then (if q < 9886966 then (if q < 9824410 then (q == 9782966) else (if q < 9845415 then (q == 9824410) else (q == 9845415))) else (if q < 9916943 then (q == 9886966) else (if q < 9930057 then (q == 9916943) else (q == 9930057)))) else (if q < 10025873 then (if q < 9988031 then (q == 9954644) else (if q < 10012310 then (q == 9988031) else (q == 10012310))) else (if q < 10068186 then (if q < 10057691 then (q == 10025873) else (q == 10057691)) else (if q < 10079254 then (q == 10068186) else (q == 10079254)))))) else (if q < 10390816 then (if q < 10262756 then (if q < 10207399 then (if q < 10178556 then (q == 10154054) else (if q < 10194910 then (q == 10178556) else (q == 10194910))) else (if q < 10218177 then (q == 10207399) else (if q < 10228378 then (q == 10218177) else (q == 10228378)))) else (if q < 10303762 then (if q < 10286465 then (q == 10262756) else (if q < 10290199 then (q == 10286465) else (q == 10290199))) else (if q < 10375321 then (if q < 10345451 then (q == 10303762) else (q == 10345451)) else (if q < 10390173 then (q == 10375321) else (q == 10390173))))) else (if q < 10519650 then (if q < 10412464 then (if q < 10399975 then (q == 10390816) else (if q < 10407017 then (q == 10399975) else (q == 10407017))) else (if q < 10457094 then (q == 10412464) else (if q < 10493220 then (q == 10457094) else (q == 10493220)))) else (if q < 10548708 then (if q < 10524445 then (q == 10519650) else (if q < 10530501 then (q == 10524445) else (q == 10530501))) else (if q < 10573912 then (if q < 10551318 then (q == 10548708) else (q == 10551318)) else (if q < 10626864 then (q == 10573912) else (q == 10626864))))))) else (if q < 11188334 then (if q < 10857803 then (if q < 10735566 then (if q < 10644463 then (if q < 10640174 then (q == 10636468) else (if q < 10642928 then (q == 10640174) else (q == 10642928))) else (if q < 10653706 then (q == 10644463) else (if q < 10700870 then (q == 10653706) else (q == 10700870)))) else (if q < 10794171 then (if q < 10748111 then (q == 10735566) else (if q < 10789298 then (q == 10748111) else (q == 10789298))) else (if q < 10817688 then (q == 10794171) else (if q < 10845239 then (q == 10817688) else (q == 10845239))))) else (if q < 11024698 then (if q < 10942445 then (if q < 10926091 then (q == 10857803) else (if q < 10929331 then (q == 10926091) else (q == 10929331))) else (if q < 10966030 then (q == 10942445) else (if q < 10994363 then (q == 10966030) else (q == 10994363)))) else (if q < 11117273 then (if q < 11038808 then (q == 11024698) else (if q < 11092986 then (q == 11038808) else (q == 11092986))) else (if q < 11140318 then (if q < 11137708 then (q == 11117273) else (q == 11137708)) else (if q < 11147510 then (q == 11140318) else (q == 11147510)))))) else (if q < 11401241 then (if q < 11334883 then (if q < 11277147 then (if q < 11190944 then (q == 11188334) else (if q < 11267185 then (q == 11190944) else (q == 11267185))) else (if q < 11293332 then (q == 11277147) else (if q < 11298853 then (q == 11293332) else (q == 11298853)))) else (if q < 11377974 then (if q < 11355229 then (q == 11334883) else (if q < 11357839 then (q == 11355229) else (q == 11357839))) else (if q < 11387709 then (if q < 11384003 then (q == 11377974) else (q == 11384003)) else (if q < 11393965 then (q == 11387709) else (q == 11393965))))) else (if q < 11505608 then (if q < 11448405 then (if q < 11402561 then (q == 11401241) else (if q < 11426855 then (q == 11402561) else (q == 11426855))) else (if q < 11460227 then (q == 11448405) else (if q < 11484072 then (q == 11460227) else (q == 11484072)))) else (if q < 11536833 then (if q < 11516103 then (q == 11505608) else (if q < 11529217 then (q == 11516103) else (q == 11529217))) else (if q < 11565223 then (if q < 11543673 then (q == 11536833) else (q == 11543673)) else (if q < 11592774 then (q == 11565223) else (q == 11592774))))))))) else (if q < 13718235 then (if q < 12756289 then (if q < 12185168 then (if q < 11978418 then (if q < 11823238 then (if q < 11734382 then (if q < 11655316 then (q == 11633196) else (if q < 11666094 then (q == 11655316) else (q == 11666094))) else (if q < 11741898 then (q == 11734382) else (if q < 11749957 then (q == 11741898) else (q == 11749957)))) else (if q < 11938479 then (if q < 11866775 then (q == 11823238) else (if q < 11921635 then (q == 11866775) else (q == 11921635))) else (if q < 11972362 then (q == 11938479) else (if q < 11974481 then (q == 11972362) else (q == 11974481))))) else (if q < 12105374 then (if q < 12040867 then (if q < 11996625 then (q == 11978418) else (if q < 12024682 then (q == 11996625) else (q == 12024682))) else (if q < 12082418 then (q == 12040867) else (if q < 12092380 then (q == 12082418) else (q == 12092380)))) else (if q < 12150096 then (if q < 12123605 then (q == 12105374) else (if q < 12141500 then (q == 12123605) else (q == 12141500))) else (if q < 12161901 then (if q < 12152099 then (q == 12150096) else (q == 12152099)) else (if q < 12174390 then (q == 12161901) else (q == 12174390)))))) else (if q < 12472615 then (if q < 12291208 then (if q < 12263638 then (if q < 12207762 then (q == 12185168) else (if q < 12242088 then (q == 12207762) else (q == 12242088))) else (if q < 12270318 then (q == 12263638) else (if q < 12278719 then (q == 12270318) else (q == 12278719)))) else (if q < 12374008 then (if q < 12301986 then (q == 12291208) else (if q < 12305720 then (q == 12301986) else (q == 12305720))) else (if q < 12413629 then (if q < 12390362 then (q == 12374008) else (q == 12390362)) else (if q < 12451538 then (q == 12413629) else (q == 12451538))))) else (if q < 12607165 then (if q < 12565190 then (if q < 12497492 then (q == 12472615) else (if q < 12540903 then (q == 12497492) else (q == 12540903))) else (if q < 12603459 then (q == 12565190) else (if q < 12603567 then (q == 12603459) else (q == 12603567)))) else (if q < 12715102 then (if q < 12614310 then (q == 12607165) else (if q < 12636251 then (q == 12614310) else (q == 12636251))) else (if q < 12744160 then (if q < 12723983 then (q == 12715102) else (q == 12723983)) else (if q < 12746770 then (q == 12744160) else (q == 12746770))))))) else (if q < 13282706 then (if q < 12977134 then (if q < 12839915 then (if q < 12824794 then (if q < 12784679 then (q == 12756289) else (if q < 12803146 then (q == 12784679) else (q == 12803146))) else (if q < 12831920 then (q == 12824794) else (if q < 12835626 then (q == 12831920) else (q == 12835626)))) else (if q < 12899634 then (if q < 12873107 then (q == 12839915) else (if q < 12896322 then (q == 12873107) else (q == 12896322))) else (if q < 12909436 then (q == 12899634) else (if q < 12941612 then (q == 12909436) else (q == 12941612))))) else (if q < 13026254 then (if q < 12991689 then (if q < 12984750 then (q == 12977134) else (if q < 12989623 then (q == 12984750) else (q == 12989623))) else (if q < 13000401 then (q == 12991689) else (if q < 13013140 then (q == 13000401) else (q == 13013140)))) else (if q < 13108507 then (if q < 13027815 then (q == 13026254) else (if q < 13053255 then (q == 13027815) else (q == 13053255))) else (if q < 13177523 then (if q < 13164487 then (q == 13108507) else (q == 13164487)) else (if q < 13220150 then (q == 13177523) else (q == 13220150)))))) else (if q < 13503824 then (if q < 13383786 then (if q < 13354700 then (if q < 13312725 then (q == 13282706) else (if q < 13350994 then (q == 13312725) else (q == 13350994))) else (if q < 13360956 then (q == 13354700) else (if q < 13369552 then (q == 13360956) else (q == 13369552)))) else (if q < 13463926 then (if q < 13386396 then (q == 13383786) else (if q < 13422398 then (q == 13386396) else (q == 13422398))) else (if q < 13472599 then (if q < 13471518 then (q == 13463926) else (q == 13471518)) else (if q < 13500625 then (q == 13472599) else (q == 13500625))))) else (if q < 13589417 then (if q < 13550681 then (if q < 13510664 then (q == 13503824) else (if q < 13532214 then (q == 13510664) else (q == 13532214))) else (if q < 13553291 then (q == 13550681) else (if q < 13571522 then (q == 13553291) else (q == 13571522)))) else (if q < 13620642 then (if q < 13613237 then (q == 13589417) else (if q < 13615847 then (q == 13613237) else (q == 13615847))) else (if q < 13633085 then (if q < 13622307 then (q == 13620642) else (q == 13622307)) else (if q < 13640027 then (q == 13633085) else (q == 13640027)))))))) else (if q < 14840098 then (if q < 14357353 then (if q < 14008385 then (if q < 13806922 then (if q < 13749903 then (if q < 13724669 then (q == 13718235) else (if q < 13739125 then (q == 13724669) else (q == 13739125))) else (if q < 13794457 then (q == 13749903) else (if q < 13797067 then (q == 13794457) else (q == 13797067)))) else (if q < 13912022 then (if q < 13833766 then (q == 13806922) else (if q < 13899455 then (q == 13833766) else (q == 13899455))) else (if q < 13912569 then (q == 13912022) else (if q < 13945409 then (q == 13912569) else (q == 13945409))))) else (if q < 14189911 then (if q < 14108491 then (if q < 14040203 then (q == 14008385) else (if q < 14062227 then (q == 14040203) else (q == 14062227))) else (if q < 14117087 then (q == 14108491) else (if q < 14169933 then (q == 14117087) else (q == 14169933)))) else (if q < 14268977 then (if q < 14245710 then (q == 14189911) else (if q < 14258199 then (q == 14245710) else (q == 14258199))) else (if q < 14319057 then (if q < 14272711 then (q == 14268977) else (q == 14272711)) else (if q < 14347551 then (q == 14319057) else (q == 14347551)))))) else (if q < 14506957 then (if q < 14389529 then (if q < 14370734 then (if q < 14357833 then (q == 14357353) else (if q < 14363382 then (q == 14357833) else (q == 14363382))) else (if q < 14373344 then (q == 14370734) else (if q < 14380620 then (q == 14373344) else (q == 14380620)))) else (if q < 14474171 then (if q < 14439606 then (q == 14389529) else (if q < 14465770 then (q == 14439606) else (q == 14465770))) else (if q < 14497438 then (if q < 14475732 then (q == 14474171) else (q == 14475732)) else (if q < 14498794 then (q == 14497438) else (q == 14498794))))) else (if q < 14581301 then (if q < 14523052 then (if q < 14513013 then (q == 14506957) else (if q < 14520442 then (q == 14513013) else (q == 14520442))) else (if q < 14544602 then (q == 14523052) else (if q < 14556424 then (q == 14544602) else (q == 14556424)))) else (if q < 14690974 then (if q < 14625440 then (q == 14581301) else (if q < 14646990 then (q == 14625440) else (q == 14646990))) else (if q < 14798911 then (if q < 14730623 then (q == 14690974) else (q == 14730623)) else (if q < 14802617 then (q == 14798911) else (q == 14802617))))))) else (if q < 15270587 then (if q < 15061154 then (if q < 14924957 then (if q < 14908603 then (if q < 14843544 then (q == 14840098) else (if q < 14846154 then (q == 14843544) else (q == 14846154))) else (if q < 14911843 then (q == 14908603) else (if q < 14919435 then (q == 14911843) else (q == 14919435)))) else (if q < 14980131 then (if q < 14948542 then (q == 14924957) else (if q < 14951741 then (q == 14948542) else (q == 14951741))) else (if q < 14993245 then (q == 14980131) else (if q < 15020246 then (q == 14993245) else (q == 15020246))))) else (if q < 15187141 then (if q < 15120879 then (if q < 15068559 then (q == 15061154) else (if q < 15075498 then (q == 15068559) else (q == 15075498))) else (if q < 15131478 then (q == 15120879) else (if q < 15137064 then (q == 15131478) else (q == 15137064)))) else (if q < 15248296 then (if q < 15223267 then (q == 15187141) else (if q < 15242374 then (q == 15223267) else (q == 15242374))) else (if q < 15255488 then (if q < 15249697 then (q == 15248296) else (q == 15249697)) else (if q < 15258098 then (q == 15255488) else (q == 15258098)))))) else (if q < 15547735 then (if q < 15370221 then (if q < 15359939 then (if q < 15281365 then (q == 15270587) else (if q < 15303959 then (q == 15281365) else (q == 15303959))) else (if q < 15360486 then (q == 15359939) else (if q < 15366515 then (q == 15360486) else (q == 15366515)))) else (if q < 15438509 then (if q < 15372975 then (q == 15370221) else (if q < 15430917 then (q == 15372975) else (q == 15430917))) else (if q < 15488120 then (if q < 15478158 then (q == 15438509) else (q == 15478158)) else (if q < 15519345 then (q == 15488120) else (q == 15519345))))) else (if q < 15696077 then (if q < 15593689 then (if q < 15556408 then (q == 15547735) else (if q < 15587633 then (q == 15556408) else (q == 15587633))) else (if q < 15637828 then (q == 15593689) else (if q < 15659378 then (q == 15637828) else (q == 15659378)))) else (if q < 15706116 then (if q < 15700752 then (q == 15696077) else (if q < 15703362 then (q == 15700752) else (q == 15703362))) else (if q < 15805750 then (if q < 15716894 then (q == 15706116) else (q == 15716894)) else (if q < 15808689 then (q == 15805750) else (q == 15808689)))))))))) else (if q < 21881326 then (if q < 18047938 then (if q < 16878834 then (if q < 16356520 then (if q < 15995831 then (if q < 15946711 then (if q < 15852486 then (if q < 15818651 then (q == 15811299) else (if q < 15849876 then (q == 15818651) else (q == 15849876))) else (if q < 15879013 then (q == 15852486) else (if q < 15920991 then (q == 15879013) else (q == 15920991)))) else (if q < 15968359 then (if q < 15954874 then (q == 15946711) else (if q < 15960930 then (q == 15954874) else (q == 15960930))) else (if q < 15989909 then (q == 15968359) else (if q < 15992519 then (q == 15989909) else (q == 15992519))))) else (if q < 16108021 then (if q < 16029218 then (if q < 16005633 then (q == 15995831) else (if q < 16007194 then (q == 16005633) else (q == 16007194))) else (if q < 16064930 then (q == 16029218) else (if q < 16087886 then (q == 16064930) else (q == 16087886)))) else (if q < 16235655 then (if q < 16124012 then (q == 16108021) else (if q < 16156902 then (q == 16124012) else (q == 16156902))) else (if q < 16273720 then (if q < 16246150 then (q == 16235655) else (q == 16246150)) else (if q < 16291461 then (q == 16273720) else (q == 16291461)))))) else (if q < 16600021 then (if q < 16480004 then (if q < 16441162 then (if q < 16372874 then (q == 16356520) else (if q < 16385363 then (q == 16372874) else (q == 16385363))) else (if q < 16450897 then (q == 16441162) else (if q < 16464429 then (q == 16450897) else (q == 16464429)))) else (if q < 16566186 then (if q < 16523415 then (q == 16480004) else (if q < 16553285 then (q == 16523415) else (q == 16553285))) else (if q < 16568796 then (q == 16566186) else (if q < 16596822 then (q == 16568796) else (q == 16596822))))) else (if q < 16715894 then (if q < 16702409 then (if q < 16694246 then (q == 16600021) else (if q < 16697614 then (q == 16694246) else (q == 16697614))) else (if q < 16703405 then (q == 16702409) else (if q < 16708465 then (q == 16703405) else (q == 16708465)))) else (if q < 16729282 then (if q < 16718504 then (q == 16715894) else (if q < 16726672 then (q == 16718504) else (q == 16726672))) else (if q < 16818138 then (if q < 16814432 then (q == 16729282) else (q == 16814432)) else (if q < 16822427 then (q == 16818138) else (q == 16822427))))))) else (if q < 17450940 then (if q < 17120409 then (if q < 16995652 then (if q < 16891948 then (if q < 16882146 then (q == 16878834) else (if q < 16886426 then (q == 16882146) else (q == 16886426))) else (if q < 16967262 then (q == 16891948) else (if q < 16972135 then (q == 16967262) else (q == 16972135)))) else (if q < 17038996 then (if q < 17008766 then (q == 16995652) else (if q < 17035550 then (q == 17008766) else (q == 17035550))) else (if q < 17041606 then (q == 17038996) else (if q < 17104055 then (q == 17041606) else (q == 17104055))))) else (if q < 17326930 then (if q < 17270950 then (if q < 17148669 then (q == 17120409) else (if q < 17215287 then (q == 17148669) else (q == 17215287))) else (if q < 17295237 then (q == 17270950) else (if q < 17297793 then (q == 17295237) else (q == 17297793)))) else (if q < 17366298 then (if q < 17333506 then (q == 17326930) else (if q < 17337212 then (q == 17333506) else (q == 17337212))) else (if q < 17443748 then (if q < 17368908 then (q == 17366298) else (q == 17368908)) else (if q < 17445149 then (q == 17443748) else (q == 17445149)))))) else (if q < 17604819 then (if q < 17514726 then (if q < 17455111 then (if q < 17453550 then (q == 17450940) else (if q < 17454030 then (q == 17453550) else (q == 17454030))) else (if q < 17476817 then (q == 17455111) else (if q < 17486336 then (q == 17476817) else (q == 17486336)))) else (if q < 17561967 then (if q < 17533193 then (q == 17514726) else (if q < 17535803 then (q == 17533193) else (q == 17535803))) else (if q < 17571929 then (if q < 17565673 then (q == 17561967) else (q == 17565673)) else (if q < 17603154 then (q == 17571929) else (q == 17603154))))) else (if q < 17894534 then (if q < 17714797 then (if q < 17626369 then (q == 17604819) else (if q < 17707181 then (q == 17626369) else (q == 17707181))) else (if q < 17721637 then (q == 17714797) else (if q < 17743187 then (q == 17721637) else (q == 17743187)))) else (if q < 17927921 then (if q < 17896204 then (q == 17894534) else (if q < 17898814 then (q == 17896204) else (q == 17898814))) else (if q < 18044739 then (if q < 17962822 then (q == 17927921) else (q == 17962822)) else (if q < 18045328 then (q == 18044739) else (q == 18045328)))))))) else (if q < 19793811 then (if q < 18934253 then (if q < 18339865 then (if q < 18227675 then (if q < 18152445 then (if q < 18091003 then (q == 18047938) else (if q < 18116443 then (q == 18091003) else (q == 18116443))) else (if q < 18202646 then (q == 18152445) else (if q < 18225065 then (q == 18202646) else (q == 18225065)))) else (if q < 18301569 then (if q < 18240711 then (q == 18227675) else (if q < 18283338 then (q == 18240711) else (q == 18283338))) else (if q < 18319464 then (q == 18301569) else (if q < 18330063 then (q == 18319464) else (q == 18330063))))) else (if q < 18527114 then (if q < 18456683 then (if q < 18345894 then (q == 18339865) else (if q < 18352354 then (q == 18345894) else (q == 18352354))) else (if q < 18469172 then (q == 18456683) else (if q < 18488598 then (q == 18469172) else (q == 18488598)))) else (if q < 18781423 then (if q < 18563813 then (q == 18527114) else (if q < 18675456 then (q == 18563813) else (q == 18675456))) else (if q < 18792274 then (if q < 18785129 then (q == 18781423) else (q == 18785129)) else (if q < 18901947 then (q == 18792274) else (q == 18901947)))))) else (if q < 19410739 then (if q < 19087400 then (if q < 18975757 then (if q < 18962643 then (q == 18934253) else (if q < 18975210 then (q == 18962643) else (q == 18975210))) else (if q < 19051071 then (q == 18975757) else (if q < 19077598 then (q == 19051071) else (q == 19077598)))) else (if q < 19204218 then (if q < 19103391 then (q == 19087400) else (if q < 19128224 then (q == 19103391) else (q == 19128224))) else (if q < 19295119 then (if q < 19253099 then (q == 19204218) else (q == 19253099)) else (if q < 19342451 then (q == 19295119) else (q == 19342451))))) else (if q < 19576201 then (if q < 19532664 then (if q < 19421021 then (q == 19410739) else (if q < 19528958 then (q == 19421021) else (q == 19528958))) else (if q < 19538920 then (q == 19532664) else (if q < 19570145 then (q == 19538920) else (q == 19570145)))) else (if q < 19681788 then (if q < 19649482 then (q == 19576201) else (if q < 19672982 then (q == 19649482) else (q == 19672982))) else (if q < 19710178 then (if q < 19688628 then (q == 19681788) else (q == 19688628)) else (if q < 19791201 then (q == 19710178) else (q == 19791201))))))) else (if q < 20701016 then (if q < 20423127 then (if q < 19978343 then (if q < 19936515 then (if q < 19798606 then (q == 19793811) else (if q < 19861525 then (q == 19798606) else (q == 19861525))) else (if q < 19972421 then (q == 19936515) else (if q < 19975031 then (q == 19972421) else (q == 19975031)))) else (if q < 20089986 then (if q < 19988145 then (q == 19978343) else (if q < 20011730 then (q == 19988145) else (q == 20011730))) else (if q < 20286455 then (q == 20089986) else (if q < 20420517 then (q == 20286455) else (q == 20420517))))) else (if q < 20551308 then (if q < 20436163 then (if q < 20423674 then (q == 20423127) else (if q < 20433409 then (q == 20423674) else (q == 20433409))) else (if q < 20541346 then (q == 20436163) else (if q < 20548698 then (q == 20541346) else (q == 20548698)))) else (if q < 20582533 then (if q < 20572407 then (q == 20551308) else (if q < 20576141 then (q == 20572407) else (q == 20576141))) else (if q < 20684050 then (if q < 20676758 then (q == 20582533) else (q == 20676758)) else (if q < 20698406 then (q == 20684050) else (q == 20698406)))))) else (if q < 21378928 then (if q < 21021508 then (if q < 20759265 then (if q < 20722566 then (q == 20701016) else (if q < 20743036 then (q == 20722566) else (q == 20743036))) else (if q < 20868938 then (q == 20759265) else (if q < 21018062 then (q == 20868938) else (q == 21018062)))) else (if q < 21212033 then (if q < 21024118 then (q == 21021508) else (if q < 21171209 then (q == 21024118) else (q == 21171209))) else (if q < 21309442 then (if q < 21298843 then (q == 21212033) else (q == 21298843)) else (if q < 21323676 then (q == 21309442) else (q == 21323676))))) else (if q < 21553127 then (if q < 21436062 then (if q < 21426260 then (q == 21378928) else (if q < 21433452 then (q == 21426260) else (q == 21433452))) else (if q < 21448551 then (q == 21436062) else (if q < 21490571 then (q == 21448551) else (q == 21490571)))) else (if q < 21734347 then (if q < 21584795 then (q == 21553127) else (if q < 21616473 then (q == 21584795) else (q == 21616473))) else (if q < 21771653 then (if q < 21765597 then (q == 21734347) else (q == 21765597)) else (if q < 21878716 then (q == 21771653) else (q == 21878716))))))))) else (if q < 27327548 then (if q < 24655784 then (if q < 23551786 then (if q < 22628861 then (if q < 22173795 then (if q < 22027840 then (if q < 21945334 then (q == 21881326) else (if q < 22020324 then (q == 21945334) else (q == 22020324))) else (if q < 22030450 then (q == 22027840) else (if q < 22056977 then (q == 22030450) else (q == 22056977)))) else (if q < 22310624 then (if q < 22183597 then (q == 22173795) else (if q < 22224421 then (q == 22183597) else (q == 22224421))) else (if q < 22391316 then (q == 22310624) else (if q < 22460332 then (q == 22391316) else (q == 22460332))))) else (if q < 22957722 then (if q < 22777985 then (if q < 22659950 then (q == 22628861) else (if q < 22767859 then (q == 22659950) else (q == 22767859))) else (if q < 22783434 then (q == 22777985) else (if q < 22826845 then (q == 22783434) else (q == 22826845)))) else (if q < 23182264 then (if q < 23001044 then (q == 22957722) else (if q < 23032712 then (q == 23001044) else (q == 23032712))) else (if q < 23393251 then (if q < 23195378 then (q == 23182264) else (q == 23195378)) else (if q < 23407485 then (q == 23393251) else (q == 23407485)))))) else (if q < 24140786 then (if q < 23758541 then (if q < 23640642 then (if q < 23574380 then (q == 23551786) else (if q < 23636936 then (q == 23574380) else (q == 23636936))) else (if q < 23672338 then (q == 23640642) else (if q < 23748579 then (q == 23672338) else (q == 23748579)))) else (if q < 23818156 then (if q < 23780247 then (q == 23758541) else (if q < 23789766 then (q == 23780247) else (q == 23789766))) else (if q < 23908249 then (if q < 23839233 then (q == 23818156) else (q == 23839233)) else (if q < 23929799 then (q == 23908249) else (q == 23929799))))) else (if q < 24405639 then (if q < 24358307 then (if q < 24191412 then (q == 24140786) else (if q < 24231351 then (q == 24191412) else (q == 24231351))) else (if q < 24394433 then (q == 24358307) else (if q < 24403029 then (q == 24394433) else (q == 24403029)))) else (if q < 24544141 then (if q < 24419873 then (q == 24405639) else (if q < 24506076 then (q == 24419873) else (q == 24506076))) else (if q < 24643295 then (if q < 24586768 then (q == 24544141) else (q == 24586768)) else (if q < 24649324 then (q == 24643295) else (q == 24649324))))))) else (if q < 25879631 then (if q < 25306188 then (if q < 25084853 then (if q < 24867243 then (if q < 24666562 then (q == 24655784) else (if q < 24830544 then (q == 24666562) else (q == 24830544))) else (if q < 24978886 then (q == 24867243) else (if q < 24999703 then (q == 24978886) else (q == 24999703)))) else (if q < 25237683 then (if q < 25088559 then (q == 25084853) else (if q < 25153174 then (q == 25088559) else (q == 25153174))) else (if q < 25266073 then (q == 25237683) else (if q < 25279187 then (q == 25266073) else (q == 25279187))))) else (if q < 25724451 then (if q < 25473083 then (if q < 25390830 then (q == 25306188) else (if q < 25406821 then (q == 25390830) else (q == 25406821))) else (if q < 25556529 then (q == 25473083) else (if q < 25639329 then (q == 25556529) else (q == 25639329)))) else (if q < 25832388 then (if q < 25747238 then (q == 25724451) else (if q < 25806224 then (q == 25747238) else (q == 25806224))) else (if q < 25842350 then (if q < 25836094 then (q == 25832388) else (q == 25836094)) else (if q < 25873575 then (q == 25842350) else (q == 25873575)))))) else (if q < 26727104 then (if q < 26278461 then (if q < 26013608 then (if q < 25985218 then (q == 25879631) else (if q < 25992058 then (q == 25985218) else (q == 25992058))) else (if q < 26097241 then (q == 26013608) else (if q < 26164955 then (q == 26097241) else (q == 26164955)))) else (if q < 26386864 then (if q < 26291575 then (q == 26278461) else (if q < 26315160 then (q == 26291575) else (q == 26315160))) else (if q < 26589885 then (if q < 26553759 then (q == 26386864) else (q == 26553759)) else (if q < 26616315 then (q == 26589885) else (q == 26616315))))) else (if q < 26854738 then (if q < 26750371 then (if q < 26736839 then (q == 26727104) else (if q < 26739593 then (q == 26736839) else (q == 26739593))) else (if q < 26797535 then (q == 26750371) else (if q < 26844776 then (q == 26797535) else (q == 26844776)))) else (if q < 27025996 then (if q < 26885963 then (q == 26854738) else (if q < 27004446 then (q == 26885963) else (q == 27004446))) else (if q < 27172368 then (if q < 27062695 then (q == 27025996) else (q == 27062695)) else (if q < 27321492 then (q == 27172368) else (q == 27321492)))))))) else (if q < 30151747 then (if q < 28487027 then (if q < 27846622 then (if q < 27602273 then (if q < 27474639 then (if q < 27373812 then (q == 27327548) else (if q < 27389997 then (q == 27373812) else (q == 27389997))) else (if q < 27523520 then (q == 27474639) else (if q < 27556892 then (q == 27523520) else (q == 27556892)))) else (if q < 27739492 then (if q < 27612872 then (q == 27602273) else (if q < 27731091 then (q == 27612872) else (q == 27731091))) else (if q < 27751981 then (q == 27739492) else (if q < 27762759 then (q == 27751981) else (q == 27762759))))) else (if q < 28184756 then (if q < 28064232 then (if q < 27912311 then (q == 27846622) else (if q < 27919903 then (q == 27912311) else (q == 27919903))) else (if q < 28069027 then (q == 28064232) else (if q < 28075083 then (q == 28069027) else (q == 28075083)))) else (if q < 28258566 then (if q < 28245452 then (q == 28184756) else (if q < 28248764 then (q == 28245452) else (q == 28248764))) else (if q < 28360407 then (if q < 28333880 then (q == 28258566) else (q == 28333880)) else (if q < 28402385 then (q == 28360407) else (q == 28402385)))))) else (if q < 29261152 then (if q < 28821729 then (if q < 28638296 then (if q < 28488588 then (q == 28487027) else (if q < 28569280 then (q == 28488588) else (q == 28569280))) else (if q < 28703830 then (q == 28638296) else (if q < 28811767 then (q == 28703830) else (q == 28811767)))) else (if q < 28961398 then (if q < 28852954 then (q == 28821729) else (if q < 28932291 then (q == 28852954) else (q == 28932291))) else (if q < 28992987 then (if q < 28971437 then (q == 28961398) else (q == 28971437)) else (if q < 29081415 then (q == 28992987) else (q == 29081415))))) else (if q < 29718972 then (if q < 29569264 then (if q < 29294539 then (q == 29261152) else (if q < 29373342 then (q == 29294539) else (q == 29373342))) else (if q < 29696681 then (q == 29569264) else (if q < 29706483 then (q == 29696681) else (q == 29706483)))) else (if q < 29818606 then (if q < 29729750 then (q == 29718972) else (if q < 29814900 then (q == 29729750) else (q == 29814900))) else (if q < 29996120 then (if q < 29967730 then (q == 29818606) else (q == 29967730)) else (if q < 30042074 then (q == 29996120) else (q == 30042074))))))) else (if q < 32794279 then (if q < 31045207 then (if q < 30572397 then (if q < 30444216 then (if q < 30300871 then (q == 30151747) else (if q < 30369376 then (q == 30300871) else (q == 30369376))) else (if q < 30454018 then (q == 30444216) else (if q < 30536271 then (q == 30454018) else (q == 30536271)))) else (if q < 30827288 then (if q < 30709069 then (q == 30572397) else (if q < 30722105 then (q == 30709069) else (q == 30722105))) else (if q < 30899282 then (q == 30827288) else (if q < 31008508 then (q == 30899282) else (q == 31008508))))) else (if q < 31734493 then (if q < 31456604 then (if q < 31048406 then (q == 31045207) else (if q < 31228143 then (q == 31048406) else (q == 31228143))) else (if q < 31457151 then (q == 31456604) else (if q < 31584785 then (q == 31457151) else (q == 31584785)))) else (if q < 32057595 then (if q < 31902415 then (q == 31734493) else (if q < 32051539 then (q == 31902415) else (q == 32051539))) else (if q < 32469539 then (if q < 32342919 then (q == 32057595) else (q == 32342919)) else (if q < 32676060 then (q == 32469539) else (q == 32676060)))))) else (if q < 36033180 then (if q < 33701484 then (if q < 33063927 then (if q < 32914803 then (q == 32794279) else (if q < 32975499 then (q == 32914803) else (q == 32975499))) else (if q < 33423595 then (q == 33063927) else (if q < 33551776 then (q == 33423595) else (q == 33551776)))) else (if q < 34436530 then (if q < 34024586 then (q == 33701484) else (if q < 34426728 then (q == 34024586) else (q == 34426728))) else (if q < 35030918 then (if q < 34881794 then (q == 34436530) else (q == 34881794)) else (if q < 35439116 then (q == 35030918) else (q == 35439116))))) else (if q < 39855206 then (if q < 37406107 then (if q < 36672806 then (q == 36033180) else (if q < 36839701 then (q == 36672806) else (q == 36839701))) else (if q < 39097709 then (q == 37406107) else (if q < 39278929 then (q == 39097709) else (q == 39278929)))) else (if q < 40739960 then (if q < 40004914 then (q == 39855206) else (if q < 40328016 then (q == 40004914) else (q == 40328016))) else (if q < 41334348 then (if q < 41185224 then (q == 40739960) else (q == 41185224)) else (if q < 43709537 then (q == 41334348) else (q == 43709537)))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 239061468 7490859 hit4) (upCost.drop 0) 4 54269327 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan (hit4) (downCost.drop 3) 4 43709537 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan (hit4) (downCost.drop 5) 3 41171079 2538458 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan (hit4) (downCost.drop 5) 2 35235852 8473685 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan (hit4) (downCost.drop 4) 3 41171079 2538458 = false := by
  change scan (hit4) (5935227 :: downCost.drop 5) 3 41171079 2538458 = false
  exact scan_reassemble (hit4) 5935227 (downCost.drop 5) 3 41171079 2538458
    (by decide) (by decide) down4Chunk1 down4Chunk2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan (hit4) (downCost.drop 4) 2 36874787 6834750 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan (hit4) (downCost.drop 3) 3 41171079 2538458 = false := by
  change scan (hit4) (4296292 :: downCost.drop 4) 3 41171079 2538458 = false
  exact scan_reassemble (hit4) 4296292 (downCost.drop 4) 3 41171079 2538458
    (by decide) (by decide) down4Chunk3 down4Chunk4

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan (hit4) (downCost.drop 2) 4 43709537 0 = false := by
  change scan (hit4) (2538458 :: downCost.drop 3) 4 43709537 0 = false
  exact scan_reassemble (hit4) 2538458 (downCost.drop 3) 4 43709537 0
    (by decide) (by decide) down4Chunk0 down4Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan (hit4) (downCost.drop 5) 3 43053428 656109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan (hit4) (downCost.drop 5) 2 37118201 6591336 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan (hit4) (downCost.drop 4) 3 43053428 656109 = false := by
  change scan (hit4) (5935227 :: downCost.drop 5) 3 43053428 656109 = false
  exact scan_reassemble (hit4) 5935227 (downCost.drop 5) 3 43053428 656109
    (by decide) (by decide) down4Chunk7 down4Chunk8

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan (hit4) (downCost.drop 4) 2 38757136 4952401 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan (hit4) (downCost.drop 3) 3 43053428 656109 = false := by
  change scan (hit4) (4296292 :: downCost.drop 4) 3 43053428 656109 = false
  exact scan_reassemble (hit4) 4296292 (downCost.drop 4) 3 43053428 656109
    (by decide) (by decide) down4Chunk9 down4Chunk10

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan (hit4) (downCost.drop 5) 2 40514970 3194567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan (hit4) (downCost.drop 5) 1 34579743 9129794 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan (hit4) (downCost.drop 4) 2 40514970 3194567 = false := by
  change scan (hit4) (5935227 :: downCost.drop 5) 2 40514970 3194567 = false
  exact scan_reassemble (hit4) 5935227 (downCost.drop 5) 2 40514970 3194567
    (by decide) (by decide) down4Chunk12 down4Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan (hit4) (downCost.drop 4) 1 36218678 7490859 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan (hit4) (downCost.drop 3) 2 40514970 3194567 = false := by
  change scan (hit4) (4296292 :: downCost.drop 4) 2 40514970 3194567 = false
  exact scan_reassemble (hit4) 4296292 (downCost.drop 4) 2 40514970 3194567
    (by decide) (by decide) down4Chunk14 down4Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan (hit4) (downCost.drop 2) 3 43053428 656109 = false := by
  change scan (hit4) (2538458 :: downCost.drop 3) 3 43053428 656109 = false
  exact scan_reassemble (hit4) 2538458 (downCost.drop 3) 3 43053428 656109
    (by decide) (by decide) down4Chunk11 down4Chunk16

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan (hit4) (downCost.drop 1) 4 43709537 0 = false := by
  change scan (hit4) (656109 :: downCost.drop 2) 4 43709537 0 = false
  exact scan_reassemble (hit4) 656109 (downCost.drop 2) 4 43709537 0
    (by decide) (by decide) down4Chunk6 down4Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan (hit4) (downCost.drop 6) 3 43709537 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan (hit4) (downCost.drop 6) 2 35292129 8417408 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan (hit4) (downCost.drop 5) 3 43709537 0 = false := by
  change scan (hit4) (8417408 :: downCost.drop 6) 3 43709537 0 = false
  exact scan_reassemble (hit4) 8417408 (downCost.drop 6) 3 43709537 0
    (by decide) (by decide) down4Chunk19 down4Chunk20

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan (hit4) (downCost.drop 5) 2 37774310 5935227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan (hit4) (downCost.drop 4) 3 43709537 0 = false := by
  change scan (hit4) (5935227 :: downCost.drop 5) 3 43709537 0 = false
  exact scan_reassemble (hit4) 5935227 (downCost.drop 5) 3 43709537 0
    (by decide) (by decide) down4Chunk21 down4Chunk22

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan (hit4) (downCost.drop 4) 2 39413245 4296292 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan (hit4) (downCost.drop 3) 3 43709537 0 = false := by
  change scan (hit4) (4296292 :: downCost.drop 4) 3 43709537 0 = false
  exact scan_reassemble (hit4) 4296292 (downCost.drop 4) 3 43709537 0
    (by decide) (by decide) down4Chunk23 down4Chunk24

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan (hit4) (downCost.drop 5) 2 41171079 2538458 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan (hit4) (downCost.drop 5) 1 35235852 8473685 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk28 : scan (hit4) (downCost.drop 4) 2 41171079 2538458 = false := by
  change scan (hit4) (5935227 :: downCost.drop 5) 2 41171079 2538458 = false
  exact scan_reassemble (hit4) 5935227 (downCost.drop 5) 2 41171079 2538458
    (by decide) (by decide) down4Chunk26 down4Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk29 : scan (hit4) (downCost.drop 4) 1 36874787 6834750 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk30 : scan (hit4) (downCost.drop 3) 2 41171079 2538458 = false := by
  change scan (hit4) (4296292 :: downCost.drop 4) 2 41171079 2538458 = false
  exact scan_reassemble (hit4) 4296292 (downCost.drop 4) 2 41171079 2538458
    (by decide) (by decide) down4Chunk28 down4Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk31 : scan (hit4) (downCost.drop 2) 3 43709537 0 = false := by
  change scan (hit4) (2538458 :: downCost.drop 3) 3 43709537 0 = false
  exact scan_reassemble (hit4) 2538458 (downCost.drop 3) 3 43709537 0
    (by decide) (by decide) down4Chunk25 down4Chunk30

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk32 : scan (hit4) (downCost.drop 9) 2 43053428 656109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk33 : scan (hit4) (downCost.drop 9) 1 32038753 11670784 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk34 : scan (hit4) (downCost.drop 8) 2 43053428 656109 = false := by
  change scan (hit4) (11014675 :: downCost.drop 9) 2 43053428 656109 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 9) 2 43053428 656109
    (by decide) (by decide) down4Chunk32 down4Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk35 : scan (hit4) (downCost.drop 8) 1 32860574 10848963 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk36 : scan (hit4) (downCost.drop 7) 2 43053428 656109 = false := by
  change scan (hit4) (10192854 :: downCost.drop 8) 2 43053428 656109 = false
  exact scan_reassemble (hit4) 10192854 (downCost.drop 8) 2 43053428 656109
    (by decide) (by decide) down4Chunk34 down4Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk37 : scan (hit4) (downCost.drop 7) 1 34175212 9534325 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk38 : scan (hit4) (downCost.drop 6) 2 43053428 656109 = false := by
  change scan (hit4) (8878216 :: downCost.drop 7) 2 43053428 656109 = false
  exact scan_reassemble (hit4) 8878216 (downCost.drop 7) 2 43053428 656109
    (by decide) (by decide) down4Chunk36 down4Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk39 : scan (hit4) (downCost.drop 6) 1 34636020 9073517 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk40 : scan (hit4) (downCost.drop 5) 2 43053428 656109 = false := by
  change scan (hit4) (8417408 :: downCost.drop 6) 2 43053428 656109 = false
  exact scan_reassemble (hit4) 8417408 (downCost.drop 6) 2 43053428 656109
    (by decide) (by decide) down4Chunk38 down4Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk41 : scan (hit4) (downCost.drop 5) 1 37118201 6591336 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk42 : scan (hit4) (downCost.drop 4) 2 43053428 656109 = false := by
  change scan (hit4) (5935227 :: downCost.drop 5) 2 43053428 656109 = false
  exact scan_reassemble (hit4) 5935227 (downCost.drop 5) 2 43053428 656109
    (by decide) (by decide) down4Chunk40 down4Chunk41

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk43 : scan (hit4) (downCost.drop 4) 1 38757136 4952401 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk44 : scan (hit4) (downCost.drop 3) 2 43053428 656109 = false := by
  change scan (hit4) (4296292 :: downCost.drop 4) 2 43053428 656109 = false
  exact scan_reassemble (hit4) 4296292 (downCost.drop 4) 2 43053428 656109
    (by decide) (by decide) down4Chunk42 down4Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk45 : scan (hit4) (downCost.drop 3) 1 40514970 3194567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk46 : scan (hit4) (downCost.drop 2) 2 43053428 656109 = false := by
  change scan (hit4) (2538458 :: downCost.drop 3) 2 43053428 656109 = false
  exact scan_reassemble (hit4) 2538458 (downCost.drop 3) 2 43053428 656109
    (by decide) (by decide) down4Chunk44 down4Chunk45

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk47 : scan (hit4) (downCost.drop 1) 3 43709537 0 = false := by
  change scan (hit4) (656109 :: downCost.drop 2) 3 43709537 0 = false
  exact scan_reassemble (hit4) 656109 (downCost.drop 2) 3 43709537 0
    (by decide) (by decide) down4Chunk31 down4Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan (hit4) (downCost.drop 0) 4 43709537 0 = false := by
  change scan (hit4) (0 :: downCost.drop 1) 4 43709537 0 = false
  exact scan_reassemble (hit4) 0 (downCost.drop 1) 4 43709537 0
    (by decide) (by decide) down4Chunk18 down4Chunk47

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=4) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 239061468 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 239061468 61760186 4 4 7490859 18050649 downCost upCost queries hit4 downOrder upOrder qBound
  · exact floor ([0,656109,2538458,4296292] : List ℕ).toFinset downCost.toFinset 4 4296292 7490859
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
private theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro x y hx hy same lower upper q hq
  have fixed : y.card=4 := by omega
  exact row4 x y hx hy (by omega) fixed hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := SparseExchangePoints.answer
