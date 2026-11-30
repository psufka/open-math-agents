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



private def downCost : List ℕ := [8878216,10192854,11014675,11409761,12169196,14214421,15938922,16197675,16692052,16927988,18001239,18195645,18740981,19232434,19531953,19941697,20307062,20419567,20917831,21005438,21246169,21389316,21793888,21885093,21927087,22004290,22039667,22104380,22211826,22275509,22310960,22354926,22367370,22389289,22415561,22422763,22440375,22452920,22459007,22461478,22465443,22469404,22470305,22472086,22472709,22472904,22473133,22473191,22473242]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 253414103+93607380 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 27991306 then (if q < 22752917 then (if q < 20804502 then (if q < 19986959 then (if q < 19486811 then (if q < 19316713 then (if q < 19171223 then (if q < 19103513 then (q == 19084993) else (if q < 19153281 then (q == 19103513) else (q == 19153281))) else (if q < 19236814 then (q == 19171223) else (if q < 19239424 then (q == 19236814) else (q == 19239424)))) else (if q < 19399684 then (if q < 19319615 then (q == 19316713) else (if q < 19393555 then (q == 19319615) else (q == 19393555))) else (if q < 19436654 then (if q < 19409522 then (q == 19399684) else (q == 19409522)) else (if q < 19436871 then (q == 19436654) else (q == 19436871))))) else (if q < 19665332 then (if q < 19554332 then (if q < 19537540 then (q == 19486811) else (if q < 19553689 then (q == 19537540) else (q == 19553689))) else (if q < 19622016 then (if q < 19604067 then (q == 19554332) else (q == 19604067)) else (if q < 19656720 then (q == 19622016) else (q == 19656720)))) else (if q < 19832528 then (if q < 19720885 then (q == 19665332) else (if q < 19792114 then (q == 19720885) else (q == 19792114))) else (if q < 19921573 then (if q < 19869498 then (q == 19832528) else (q == 19869498)) else (if q < 19986316 then (q == 19921573) else (q == 19986316)))))) else (if q < 20419300 then (if q < 20165669 then (if q < 20067150 then (if q < 19989861 then (q == 19986959) else (if q < 20056967 then (q == 19989861) else (q == 20056967))) else (if q < 20118803 then (if q < 20075704 then (q == 20067150) else (q == 20075704)) else (if q < 20157057 then (q == 20118803) else (q == 20157057)))) else (if q < 20252104 then (if q < 20184189 then (q == 20165669) else (if q < 20184406 then (q == 20184189) else (q == 20184406))) else (if q < 20301224 then (if q < 20285999 then (q == 20252104) else (q == 20285999)) else (if q < 20332003 then (q == 20301224) else (q == 20332003))))) else (if q < 20557465 then (if q < 20499199 then (if q < 20421910 then (q == 20419300) else (if q < 20440647 then (q == 20421910) else (q == 20440647))) else (if q < 20508331 then (if q < 20505390 then (q == 20499199) else (q == 20505390)) else (if q < 20549928 then (q == 20508331) else (q == 20549928)))) else (if q < 20619140 then (if q < 20576041 then (q == 20557465) else (if q < 20617033 then (q == 20576041) else (q == 20617033))) else (if q < 20733851 then (if q < 20669108 then (q == 20619140) else (q == 20669108)) else (if q < 20754695 then (q == 20733851) else (q == 20754695))))))) else (if q < 21888564 then (if q < 21190149 then (if q < 21002249 then (if q < 20866338 then (if q < 20841472 then (q == 20804502) else (if q < 20851077 then (q == 20841472) else (q == 20851077))) else (if q < 20998740 then (q == 20866338) else (if q < 20999639 then (q == 20998740) else (q == 20999639)))) else (if q < 21168802 then (if q < 21051984 then (q == 21002249) else (if q < 21079538 then (q == 21051984) else (q == 21079538))) else (if q < 21187322 then (if q < 21169445 then (q == 21168802) else (q == 21169445)) else (if q < 21187539 then (q == 21187322) else (q == 21187539))))) else (if q < 21632323 then (if q < 21517778 then (if q < 21283704 then (q == 21190149) else (if q < 21366675 then (q == 21283704) else (q == 21366675))) else (if q < 21523621 then (if q < 21520680 then (q == 21517778) else (q == 21520680)) else (if q < 21589007 then (q == 21523621) else (q == 21589007)))) else (if q < 21748242 then (if q < 21687876 then (q == 21632323) else (if q < 21690817 then (q == 21687876) else (q == 21690817))) else (if q < 21767083 then (if q < 21749141 then (q == 21748242) else (q == 21749141)) else (if q < 21799519 then (q == 21767083) else (q == 21799519)))))) else (if q < 22298994 then (if q < 22159513 then (if q < 21953307 then (if q < 21916337 then (q == 21888564) else (if q < 21937684 then (q == 21916337) else (q == 21937684))) else (if q < 22005382 then (if q < 21965853 then (q == 21953307) else (q == 21965853)) else (if q < 22023958 then (q == 22005382) else (q == 22023958)))) else (if q < 22199927 then (if q < 22181226 then (q == 22159513) else (if q < 22199710 then (q == 22181226) else (q == 22199710))) else (if q < 22268215 then (if q < 22202612 then (q == 22199927) else (q == 22202612)) else (if q < 22271156 then (q == 22268215) else (q == 22271156))))) else (if q < 22524456 then (if q < 22446657 then (if q < 22369808 then (q == 22298994) else (if q < 22441955 then (q == 22369808) else (q == 22441955))) else (if q < 22495777 then (if q < 22466190 then (q == 22446657) else (q == 22466190)) else (if q < 22516919 then (q == 22495777) else (q == 22516919)))) else (if q < 22635456 then (if q < 22533068 then (q == 22524456) else (if q < 22592140 then (q == 22533068) else (q == 22592140))) else (if q < 22700264 then (if q < 22636099 then (q == 22635456) else (q == 22636099)) else (if q < 22700842 then (q == 22700264) else (q == 22700842)))))))) else (if q < 25062050 then (if q < 23883328 then (if q < 23382196 then (if q < 23075012 then (if q < 22950147 then (if q < 22771493 then (q == 22752917) else (if q < 22930728 then (q == 22771493) else (q == 22930728))) else (if q < 22965695 then (q == 22950147) else (if q < 23046529 then (q == 22965695) else (q == 23046529)))) else (if q < 23171901 then (if q < 23082549 then (q == 23075012) else (if q < 23135793 then (q == 23082549) else (q == 23135793))) else (if q < 23215000 then (if q < 23194192 then (q == 23171901) else (q == 23194192)) else (if q < 23280603 then (q == 23215000) else (q == 23280603))))) else (if q < 23647844 then (if q < 23536844 then (if q < 23382991 then (q == 23382196) else (if q < 23385601 then (q == 23382991) else (q == 23385601))) else (if q < 23607430 then (if q < 23604528 then (q == 23536844) else (q == 23604528)) else (if q < 23629143 then (q == 23607430) else (q == 23629143)))) else (if q < 23715233 then (if q < 23678263 then (q == 23647844) else (if q < 23713230 then (q == 23678263) else (q == 23713230))) else (if q < 23734074 then (if q < 23716132 then (q == 23715233) else (q == 23716132)) else (if q < 23774626 then (q == 23734074) else (q == 23774626)))))) else (if q < 24395379 then (if q < 24166701 then (if q < 23972373 then (if q < 23943694 then (q == 23883328) else (if q < 23962535 then (q == 23943694) else (q == 23962535))) else (if q < 24094937 then (if q < 24049662 then (q == 23972373) else (q == 24049662)) else (if q < 24148181 then (q == 24094937) else (q == 24148181)))) else (if q < 24265035 then (if q < 24166918 then (q == 24166701) else (if q < 24257498 then (q == 24166918) else (q == 24257498))) else (if q < 24354965 then (if q < 24283736 then (q == 24265035) else (q == 24283736)) else (if q < 24376678 then (q == 24354965) else (q == 24376678))))) else (if q < 24728520 then (if q < 24619818 then (if q < 24462768 then (q == 24395379) else (if q < 24530466 then (q == 24462768) else (q == 24530466))) else (if q < 24725011 then (if q < 24719908 then (q == 24619818) else (q == 24719908)) else (if q < 24727621 then (q == 24725011) else (q == 24727621)))) else (if q < 24895716 then (if q < 24787014 then (q == 24728520) else (if q < 24848850 then (q == 24787014) else (q == 24848850))) else (if q < 24982151 then (if q < 24897719 then (q == 24895716) else (q == 24897719)) else (if q < 24984761 then (q == 24982151) else (q == 24984761))))))) else (if q < 26479188 then (if q < 25731653 then (if q < 25367353 then (if q < 25181991 then (if q < 25126180 then (q == 25062050) else (if q < 25138892 then (q == 25126180) else (q == 25138892))) else (if q < 25278001 then (if q < 25277423 then (q == 25181991) else (q == 25277423)) else (if q < 25349187 then (q == 25278001) else (q == 25349187)))) else (if q < 25571519 then (if q < 25475156 then (q == 25367353) else (if q < 25542854 then (q == 25475156) else (q == 25542854))) else (if q < 25645254 then (if q < 25614835 then (q == 25571519) else (q == 25614835)) else (if q < 25712952 then (q == 25645254) else (q == 25712952))))) else (if q < 26172928 then (if q < 25910107 then (if q < 25732296 then (q == 25731653) else (if q < 25907497 then (q == 25732296) else (q == 25907497))) else (if q < 25929526 then (if q < 25910685 then (q == 25910107) else (q == 25910685)) else (if q < 26061928 then (q == 25929526) else (q == 26061928)))) else (if q < 26290389 then (if q < 26250727 then (q == 26172928) else (if q < 26253668 then (q == 26250727) else (q == 26253668))) else (if q < 26460487 then (if q < 26362370 then (q == 26290389) else (q == 26362370)) else (if q < 26478289 then (q == 26460487) else (q == 26478289)))))) else (if q < 27244414 then (if q < 26811430 then (if q < 26725340 then (if q < 26586809 then (q == 26479188) else (if q < 26657642 then (q == 26586809) else (q == 26657642))) else (if q < 26754005 then (if q < 26744077 then (q == 26725340) else (q == 26744077)) else (if q < 26808820 then (q == 26754005) else (q == 26808820)))) else (if q < 26932659 then (if q < 26920463 then (q == 26811430) else (if q < 26923073 then (q == 26920463) else (q == 26923073))) else (if q < 27093171 then (if q < 27029041 then (q == 26932659) else (q == 27029041)) else (if q < 27176704 then (q == 27093171) else (q == 27176704))))) else (if q < 27558965 then (if q < 27355414 then (if q < 27263115 then (q == 27244414) else (if q < 27334344 then (q == 27263115) else (q == 27334344))) else (if q < 27493579 then (if q < 27472875 then (q == 27355414) else (q == 27472875)) else (if q < 27509845 then (q == 27493579) else (q == 27509845)))) else (if q < 27698644 then (if q < 27587134 then (q == 27558965) else (if q < 27660775 then (q == 27587134) else (q == 27660775))) else (if q < 27926206 then (if q < 27821208 then (q == 27698644) else (q == 27821208)) else (if q < 27945047 then (q == 27926206) else (q == 27945047))))))))) else (if q < 35203005 then (if q < 31023338 then (if q < 29439223 then (if q < 28692331 then (if q < 28256737 then (if q < 28105559 then (if q < 27993916 then (q == 27991306) else (if q < 28102949 then (q == 27993916) else (q == 28102949))) else (if q < 28191994 then (q == 28105559) else (if q < 28241114 then (q == 28191994) else (q == 28241114)))) else (if q < 28359190 then (if q < 28257380 then (q == 28256737) else (if q < 28337477 then (q == 28257380) else (q == 28337477))) else (if q < 28446179 then (if q < 28445280 then (q == 28359190) else (q == 28445280)) else (if q < 28673741 then (q == 28446179) else (q == 28673741))))) else (if q < 29003694 then (if q < 28769620 then (if q < 28711032 then (q == 28692331) else (if q < 28741451 then (q == 28711032) else (q == 28741451))) else (if q < 28827886 then (if q < 28820349 then (q == 28769620) else (q == 28820349)) else (if q < 28939529 then (q == 28827886) else (q == 28939529)))) else (if q < 29108692 then (if q < 29004272 then (q == 29003694) else (if q < 29006882 then (q == 29004272) else (q == 29006882))) else (if q < 29269125 then (if q < 29260513 then (q == 29108692) else (q == 29260513)) else (if q < 29349865 then (q == 29269125) else (q == 29349865)))))) else (if q < 30189368 then (if q < 29788199 then (if q < 29458567 then (if q < 29439866 then (q == 29439223) else (if q < 29457668 then (q == 29439866) else (q == 29457668))) else (if q < 29627766 then (if q < 29460570 then (q == 29458567) else (q == 29460570)) else (if q < 29689031 then (q == 29627766) else (q == 29689031)))) else (if q < 29893197 then (if q < 29840274 then (q == 29788199) else (if q < 29856227 then (q == 29840274) else (q == 29856227))) else (if q < 30016660 then (if q < 29912038 then (q == 29893197) else (q == 29912038)) else (if q < 30186758 then (q == 30016660) else (q == 30186758))))) else (if q < 30470348 then (if q < 30275803 then (if q < 30208105 then (q == 30189368) else (if q < 30272901 then (q == 30208105) else (q == 30272901))) else (if q < 30451611 then (if q < 30442999 then (q == 30275803) else (q == 30442999)) else (if q < 30470131 then (q == 30451611) else (q == 30470131)))) else (if q < 30640732 then (if q < 30472958 then (q == 30470348) else (if q < 30640154 then (q == 30472958) else (q == 30640154))) else (if q < 30905585 then (if q < 30902975 then (q == 30640732) else (q == 30902975)) else (if q < 30970685 then (q == 30905585) else (q == 30970685))))))) else (if q < 32723963 then (if q < 31823218 then (if q < 31316856 then (if q < 31220493 then (if q < 31075683 then (q == 31023338) else (if q < 31199146 then (q == 31075683) else (q == 31199146))) else (if q < 31236116 then (q == 31220493) else (if q < 31288191 then (q == 31236116) else (q == 31288191)))) else (if q < 31652617 then (if q < 31455387 then (q == 31316856) else (if q < 31541477 then (q == 31455387) else (q == 31541477))) else (if q < 31656022 then (if q < 31653120 then (q == 31652617) else (q == 31653120)) else (if q < 31807265 then (q == 31656022) else (q == 31807265))))) else (if q < 32223626 then (if q < 31983651 then (if q < 31874949 then (q == 31823218) else (if q < 31918265 then (q == 31874949) else (q == 31918265))) else (if q < 32085461 then (if q < 32035726 then (q == 31983651) else (q == 32035726)) else (if q < 32088071 then (q == 32085461) else (q == 32088071)))) else (if q < 32554157 then (if q < 32239892 then (q == 32223626) else (if q < 32418602 then (q == 32239892) else (q == 32418602))) else (if q < 32665800 then (if q < 32556767 then (q == 32554157) else (q == 32556767)) else (if q < 32668410 then (q == 32665800) else (q == 32668410)))))) else (if q < 33999172 then (if q < 33255182 then (if q < 32986784 then (if q < 32835606 then (q == 32723963) else (if q < 32922041 then (q == 32835606) else (q == 32922041))) else (if q < 33057435 then (if q < 32989394 then (q == 32986784) else (q == 32989394)) else (if q < 33166137 then (q == 33057435) else (q == 33166137)))) else (if q < 33422378 then (if q < 33304302 then (q == 33255182) else (if q < 33332471 then (q == 33304302) else (q == 33332471))) else (if q < 33671543 then (if q < 33566545 then (q == 33422378) else (q == 33566545)) else (if q < 33736929 then (q == 33671543) else (q == 33736929))))) else (if q < 34748710 then (if q < 34169270 then (if q < 34002074 then (q == 33999172) else (if q < 34002717 then (q == 34002074) else (q == 34002717))) else (if q < 34190617 then (if q < 34171880 then (q == 34169270) else (q == 34171880)) else (if q < 34419078 then (q == 34190617) else (q == 34419078)))) else (if q < 34919415 then (if q < 34749609 then (q == 34748710) else (if q < 34752219 then (q == 34749609) else (q == 34752219))) else (if q < 35014462 then (if q < 35005850 then (q == 34919415) else (q == 35005850)) else (if q < 35181658 then (q == 35014462) else (q == 35181658)))))))) else (if q < 41941964 then (if q < 38126648 then (if q < 36943584 then (if q < 35966163 then (if q < 35761098 then (if q < 35533536 then (q == 35203005) else (if q < 35638534 then (q == 35533536) else (q == 35638534))) else (if q < 35761997 then (q == 35761098) else (if q < 35931196 then (q == 35761997) else (q == 35931196)))) else (if q < 36215468 then (if q < 36018238 then (q == 35966163) else (if q < 36196627 then (q == 36018238) else (q == 36196627))) else (if q < 36648312 then (if q < 36386069 then (q == 36215468) else (q == 36386069)) else (if q < 36650922 then (q == 36648312) else (q == 36650922))))) else (if q < 37398457 then (if q < 37148649 then (if q < 36944162 then (q == 36943584) else (if q < 36981453 then (q == 36944162) else (q == 36981453))) else (if q < 37286814 then (if q < 37209015 then (q == 37148649) else (q == 37209015)) else (if q < 37379113 then (q == 37286814) else (q == 37379113)))) else (if q < 37728988 then (if q < 37620286 then (q == 37398457) else (if q < 37728089 then (q == 37620286) else (q == 37728089))) else (if q < 37956550 then (if q < 37844907 then (q == 37728988) else (q == 37844907)) else (if q < 37985229 then (q == 37956550) else (q == 37985229)))))) else (if q < 39923541 then (if q < 39139036 then (if q < 38732121 then (if q < 38391501 then (q == 38126648) else (if q < 38543322 then (q == 38391501) else (q == 38543322))) else (if q < 38910575 then (if q < 38734731 then (q == 38732121) else (q == 38734731)) else (if q < 39027393 then (q == 38910575) else (q == 39027393)))) else (if q < 39482266 then (if q < 39176006 then (q == 39139036) else (if q < 39292824 then (q == 39176006) else (q == 39292824))) else (if q < 39744509 then (if q < 39725808 then (q == 39482266) else (q == 39725808)) else (if q < 39811898 then (q == 39744509) else (q == 39811898))))) else (if q < 40994384 then (if q < 40475310 then (if q < 40040359 then (q == 39923541) else (if q < 40358492 then (q == 40040359) else (q == 40358492))) else (if q < 40824286 then (if q < 40494047 then (q == 40475310) else (q == 40494047)) else (if q < 40926674 then (q == 40824286) else (q == 40926674)))) else (if q < 41259815 then (if q < 41106027 then (q == 40994384) else (if q < 41222845 then (q == 41106027) else (q == 41222845))) else (if q < 41711500 then (if q < 41506435 then (q == 41259815) else (q == 41506435)) else (if q < 41939062 then (q == 41711500) else (q == 41939062))))))) else (if q < 45989862 then (if q < 43473426 then (if q < 42689499 then (if q < 42109160 then (if q < 42006772 then (q == 41941964) else (if q < 42007350 then (q == 42006772) else (q == 42007350))) else (if q < 42272203 then (if q < 42269593 then (q == 42109160) else (q == 42269593)) else (if q < 42442301 then (q == 42272203) else (q == 42442301)))) else (if q < 43121548 then (if q < 42954352 then (q == 42689499) else (if q < 43019738 then (q == 42954352) else (q == 43019738))) else (if q < 43452079 then (if q < 43189836 then (q == 43121548) else (q == 43189836)) else (if q < 43454689 then (q == 43452079) else (q == 43454689))))) else (if q < 44921343 then (if q < 43906053 then (if q < 43590244 then (q == 43473426) else (if q < 43701887 then (q == 43590244) else (q == 43701887))) else (if q < 44202224 then (if q < 44022871 then (q == 43906053) else (q == 44022871)) else (if q < 44288659 then (q == 44202224) else (q == 44288659)))) else (if q < 45205357 then (if q < 45038161 then (q == 44921343) else (if q < 45088539 then (q == 45038161) else (q == 45088539))) else (if q < 45668878 then (if q < 45557235 then (q == 45205357) else (q == 45557235)) else (if q < 45785696 then (q == 45668878) else (q == 45785696)))))) else (if q < 50209483 then (if q < 47752687 then (if q < 47002250 then (if q < 46569623 then (q == 45989862) else (if q < 46672011 then (q == 46569623) else (q == 46672011))) else (if q < 47172348 then (if q < 47005152 then (q == 47002250) else (q == 47005152)) else (if q < 47684399 then (q == 47172348) else (q == 47684399)))) else (if q < 48184736 then (if q < 48014930 then (q == 47752687) else (if q < 48017540 then (q == 48014930) else (q == 48017540))) else (if q < 49651390 then (if q < 48765075 then (q == 48184736) else (q == 48765075)) else (if q < 49768208 then (q == 49651390) else (q == 49768208))))) else (if q < 54488166 then (if q < 52293292 then (if q < 51391969 then (q == 50209483) else (if q < 51735199 then (q == 51391969) else (q == 51735199))) else (if q < 53305680 then (if q < 52747587 then (q == 52293292) else (q == 52747587)) else (if q < 53475778 then (q == 53305680) else (q == 53475778)))) else (if q < 56455157 then (if q < 55272671 then (q == 54488166) else (if q < 55954820 then (q == 55272671) else (q == 55954820))) else (if q < 59051017 then (if q < 58038629 then (q == 56455157) else (q == 58038629)) else (if q < 61018008 then (q == 59051017) else (q == 61018008))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 253414103 19071070 hit5) (upCost.drop 0) 5 74536310 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 15) 2 61018008 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 15) 1 41486055 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 14) 2 61018008 0 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 61018008 0 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 61018008 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 14) 1 41785574 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 13) 2 61018008 0 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 61018008 0 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 61018008 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 13) 1 42277027 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 12) 2 61018008 0 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 61018008 0 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 61018008 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 12) 1 42822363 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 11) 2 61018008 0 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 61018008 0 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 61018008 0
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 11) 1 43016769 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 10) 2 61018008 0 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 61018008 0 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 61018008 0
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 10) 1 44090020 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 9) 2 61018008 0 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 2 61018008 0 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 2 61018008 0
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 9) 1 44325956 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 8) 2 61018008 0 = false := by
  change scan (hit5) (16692052 :: downCost.drop 9) 2 61018008 0 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 9) 2 61018008 0
    (by decide) (by decide) down5Chunk12 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 8) 1 44820333 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 7) 2 61018008 0 = false := by
  change scan (hit5) (16197675 :: downCost.drop 8) 2 61018008 0 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 8) 2 61018008 0
    (by decide) (by decide) down5Chunk14 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 7) 1 45079086 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 6) 2 61018008 0 = false := by
  change scan (hit5) (15938922 :: downCost.drop 7) 2 61018008 0 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 7) 2 61018008 0
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 6) 1 46803587 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 5) 2 61018008 0 = false := by
  change scan (hit5) (14214421 :: downCost.drop 6) 2 61018008 0 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 6) 2 61018008 0
    (by decide) (by decide) down5Chunk18 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 5) 1 48848812 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 4) 2 61018008 0 = false := by
  change scan (hit5) (12169196 :: downCost.drop 5) 2 61018008 0 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 5) 2 61018008 0
    (by decide) (by decide) down5Chunk20 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 4) 1 49608247 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 3) 2 61018008 0 = false := by
  change scan (hit5) (11409761 :: downCost.drop 4) 2 61018008 0 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 4) 2 61018008 0
    (by decide) (by decide) down5Chunk22 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 3) 1 50003333 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 2) 2 61018008 0 = false := by
  change scan (hit5) (11014675 :: downCost.drop 3) 2 61018008 0 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 3) 2 61018008 0
    (by decide) (by decide) down5Chunk24 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 2) 1 50825154 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 1) 2 61018008 0 = false := by
  change scan (hit5) (10192854 :: downCost.drop 2) 2 61018008 0 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 2) 2 61018008 0
    (by decide) (by decide) down5Chunk26 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 1) 1 52139792 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 2 61018008 0 = false := by
  change scan (hit5) (8878216 :: downCost.drop 1) 2 61018008 0 = false
  exact scan_reassemble (hit5) 8878216 (downCost.drop 1) 2 61018008 0
    (by decide) (by decide) down5Chunk28 down5Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 253414103 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 253414103 93607380 2 5 19071070 32589372 downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([8878216,10192854] : List ℕ).toFinset downCost.toFinset 2 10192854 19071070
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := SparseExchangePoints.answer
