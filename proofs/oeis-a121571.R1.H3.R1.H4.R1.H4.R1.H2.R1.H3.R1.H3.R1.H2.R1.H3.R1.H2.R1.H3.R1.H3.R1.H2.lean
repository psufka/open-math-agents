import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1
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



private def downCost : List ℕ := [8417408,8878216,10192854,11014675,11409761,12169196,14214421,15938922,16197675,16692052,16927988,18001239,18195645,18740981,19232434,19531953,19941697,20307062,20419567,20917831,21005438,21246169,21389316,21793888,21885093,21927087,22004290,22039667,22104380,22211826,22275509,22310960,22354926,22367370,22389289,22415561,22422763,22440375,22452920,22459007,22461478,22465443,22469404,22470305,22472086,22472709,22472904,22473133,22473191,22473242]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 247535153+82212528 := by decide +kernel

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
private def hit4 (q : ℕ) : Bool := (if q < 27454584 then (if q < 22054329 then (if q < 19444738 then (if q < 18361121 then (if q < 17840080 then (if q < 17553314 then (if q < 17441671 then (if q < 17381167 then (if q < 17338843 then (if q < 17327877 then (q == 17324282) else (q == 17327877)) else (if q < 17339486 then (q == 17338843) else (q == 17339486))) else (if q < 17424240 then (if q < 17391412 then (q == 17381167) else (q == 17391412)) else (if q < 17434511 then (q == 17424240) else (if q < 17437311 then (q == 17434511) else (q == 17437311))))) else (if q < 17500114 then (if q < 17468121 then (if q < 17450486 then (q == 17441671) else (q == 17450486)) else (if q < 17477747 then (q == 17468121) else (q == 17477747))) else (if q < 17533674 then (if q < 17532942 then (q == 17500114) else (q == 17532942)) else (if q < 17538053 then (q == 17533674) else (if q < 17550884 then (q == 17538053) else (q == 17550884)))))) else (if q < 17691518 then (if q < 17660318 then (if q < 17595136 then (if q < 17564484 then (q == 17553314) else (q == 17564484)) else (if q < 17642376 then (q == 17595136) else (q == 17642376))) else (if q < 17686615 then (if q < 17673186 then (q == 17660318) else (q == 17673186)) else (if q < 17689225 then (q == 17686615) else (if q < 17691128 then (q == 17689225) else (q == 17691128))))) else (if q < 17755847 then (if q < 17706779 then (if q < 17706727 then (q == 17691518) else (q == 17706727)) else (if q < 17714308 then (q == 17706779) else (if q < 17730578 then (q == 17714308) else (q == 17730578)))) else (if q < 17779345 then (if q < 17766514 then (q == 17755847) else (q == 17766514)) else (if q < 17791597 then (q == 17779345) else (if q < 17826941 then (q == 17791597) else (q == 17826941))))))) else (if q < 18054893 then (if q < 17935643 then (if q < 17888779 then (if q < 17843356 then (if q < 17842690 then (q == 17840080) else (q == 17842690)) else (if q < 17886455 then (q == 17843356) else (q == 17886455))) else (if q < 17914649 then (if q < 17907112 then (q == 17888779) else (q == 17907112)) else (if q < 17919589 then (q == 17914649) else (if q < 17919979 then (q == 17919589) else (q == 17919979))))) else (if q < 18016546 then (if q < 17953585 then (if q < 17942769 then (q == 17935643) else (q == 17942769)) else (if q < 17971434 then (q == 17953585) else (if q < 17996821 then (q == 17971434) else (q == 17996821)))) else (if q < 18026292 then (if q < 18024083 then (q == 18016546) else (q == 18024083)) else (if q < 18039920 then (q == 18026292) else (if q < 18047356 then (q == 18039920) else (q == 18047356)))))) else (if q < 18207656 then (if q < 18130669 then (if q < 18088988 then (if q < 18086378 then (q == 18054893) else (q == 18086378)) else (if q < 18117157 then (q == 18088988) else (q == 18117157))) else (if q < 18166536 then (if q < 18135726 then (q == 18130669) else (q == 18135726)) else (if q < 18171775 then (q == 18166536) else (if q < 18182046 then (q == 18171775) else (q == 18182046))))) else (if q < 18317350 then (if q < 18281209 then (if q < 18210597 then (q == 18207656) else (q == 18210597)) else (if q < 18309813 then (q == 18281209) else (if q < 18312019 then (q == 18309813) else (q == 18312019)))) else (if q < 18335082 then (if q < 18319299 then (q == 18317350) else (q == 18319299)) else (if q < 18342619 then (q == 18335082) else (if q < 18351231 then (q == 18342619) else (q == 18351231)))))))) else (if q < 18958132 then (if q < 18662184 then (if q < 18472764 then (if q < 18436628 then (if q < 18428993 then (if q < 18364062 then (q == 18361121) else (q == 18364062)) else (if q < 18436117 then (q == 18428993) else (q == 18436117))) else (if q < 18454262 then (if q < 18454059 then (q == 18436628) else (q == 18454059)) else (if q < 18461200 then (q == 18454262) else (if q < 18461843 then (q == 18461200) else (q == 18461843))))) else (if q < 18576872 then (if q < 18546062 then (if q < 18545330 then (q == 18472764) else (q == 18545330)) else (if q < 18572843 then (q == 18546062) else (if q < 18574476 then (q == 18572843) else (q == 18574476)))) else (if q < 18607524 then (if q < 18589582 then (q == 18576872) else (q == 18589582)) else (if q < 18654647 then (q == 18607524) else (if q < 18654764 then (q == 18654647) else (q == 18654764)))))) else (if q < 18839329 then (if q < 18771618 then (if q < 18701006 then (if q < 18685574 then (q == 18662184) else (q == 18685574)) else (if q < 18764081 then (q == 18701006) else (q == 18764081))) else (if q < 18794891 then (if q < 18787403 then (q == 18771618) else (q == 18787403)) else (if q < 18802428 then (q == 18794891) else (if q < 18829084 then (q == 18802428) else (q == 18829084))))) else (if q < 18889588 then (if q < 18854471 then (if q < 18846489 then (q == 18839329) else (q == 18846489)) else (if q < 18864692 then (q == 18854471) else (if q < 18878204 then (q == 18864692) else (q == 18878204)))) else (if q < 18948031 then (if q < 18927037 then (q == 18889588) else (q == 18927037)) else (if q < 18955191 then (q == 18948031) else (if q < 18955702 then (q == 18955191) else (q == 18955702))))))) else (if q < 19184163 then (if q < 19065136 then (if q < 18999954 then (if q < 18985970 then (if q < 18975303 then (q == 18958132) else (q == 18975303)) else (if q < 18998801 then (q == 18985970) else (q == 18998801))) else (if q < 19043053 then (if q < 19036471 then (q == 18999954) else (q == 19036471)) else (if q < 19057348 then (q == 19043053) else (if q < 19064885 then (q == 19057348) else (q == 19064885))))) else (if q < 19108656 then (if q < 19095946 then (if q < 19067281 then (q == 19065136) else (q == 19067281)) else (if q < 19098766 then (q == 19095946) else (if q < 19108235 then (q == 19098766) else (q == 19108235)))) else (if q < 19128931 then (if q < 19111597 then (q == 19108656) else (q == 19111597)) else (if q < 19139045 then (q == 19128931) else (if q < 19139435 then (q == 19139045) else (q == 19139435)))))) else (if q < 19294868 then (if q < 19220044 then (if q < 19208735 then (if q < 19203764 then (q == 19184163) else (q == 19203764)) else (if q < 19211345 then (q == 19208735) else (q == 19211345))) else (if q < 19282396 then (if q < 19239514 then (q == 19220044) else (q == 19239514)) else (if q < 19291273 then (q == 19282396) else (if q < 19293597 then (q == 19291273) else (q == 19293597))))) else (if q < 19358403 then (if q < 19329361 then (if q < 19324407 then (q == 19294868) else (q == 19324407)) else (if q < 19329738 then (q == 19329361) else (if q < 19355007 then (q == 19329738) else (q == 19355007)))) else (if q < 19401502 then (if q < 19373509 then (q == 19358403) else (q == 19373509)) else (if q < 19404302 then (q == 19401502) else (if q < 19435112 then (q == 19404302) else (q == 19435112))))))))) else (if q < 20735226 then (if q < 20097660 then (if q < 19746336 then (if q < 19576619 then (if q < 19473588 then (if q < 19457439 then (if q < 19448541 then (q == 19444738) else (q == 19448541)) else (if q < 19464976 then (q == 19457439) else (q == 19464976))) else (if q < 19534295 then (if q < 19482826 then (q == 19473588) else (q == 19482826)) else (if q < 19552237 then (q == 19534295) else (if q < 19557111 then (q == 19552237) else (q == 19557111))))) else (if q < 19674572 then (if q < 19602006 then (if q < 19586864 then (q == 19576619) else (q == 19586864)) else (if q < 19637123 then (q == 19602006) else (if q < 19666545 then (q == 19637123) else (q == 19666545)))) else (if q < 19697569 then (if q < 19697355 then (q == 19674572) else (q == 19697355)) else (if q < 19722838 then (q == 19697569) else (if q < 19733505 then (q == 19722838) else (q == 19733505)))))) else (if q < 19901976 then (if q < 19814816 then (if q < 19790536 then (if q < 19784006 then (q == 19746336) else (q == 19784006)) else (if q < 19790588 then (q == 19790536) else (q == 19790588))) else (if q < 19858877 then (if q < 19855770 then (q == 19814816) else (q == 19855770)) else (if q < 19886580 then (q == 19858877) else (if q < 19886970 then (q == 19886580) else (q == 19886970))))) else (if q < 19987049 then (if q < 19959812 then (if q < 19909760 then (q == 19901976) else (q == 19909760)) else (if q < 19967579 then (q == 19959812) else (if q < 19985081 then (q == 19967579) else (q == 19985081)))) else (if q < 20012342 then (if q < 19987691 then (q == 19987049) else (q == 19987691)) else (if q < 20055441 then (q == 20012342) else (if q < 20077273 then (q == 20055441) else (q == 20077273))))))) else (if q < 20444890 then (if q < 20304646 then (if q < 20198043 then (if q < 20121044 then (if q < 20110101 then (q == 20097660) else (q == 20110101)) else (if q < 20149037 then (q == 20121044) else (q == 20149037))) else (if q < 20221123 then (if q < 20219535 then (q == 20198043) else (q == 20219535)) else (if q < 20250345 then (q == 20221123) else (if q < 20294406 then (q == 20250345) else (q == 20294406))))) else (if q < 20403108 then (if q < 20318222 then (if q < 20307256 then (q == 20304646) else (q == 20307256)) else (if q < 20326121 then (q == 20318222) else (if q < 20351508 then (q == 20326121) else (q == 20351508)))) else (if q < 20414080 then (if q < 20403619 then (q == 20403108) else (q == 20403619)) else (if q < 20416690 then (q == 20414080) else (if q < 20421050 then (q == 20416690) else (q == 20421050)))))) else (if q < 20556573 then (if q < 20512802 then (if q < 20447871 then (if q < 20447500 then (q == 20444890) else (q == 20447500)) else (if q < 20477364 then (q == 20447871) else (q == 20477364))) else (if q < 20538071 then (if q < 20513053 then (q == 20512802) else (q == 20513053)) else (if q < 20543863 then (q == 20538071) else (if q < 20546683 then (q == 20543863) else (q == 20546683))))) else (if q < 20670321 then (if q < 20574515 then (if q < 20560887 then (q == 20556573) else (q == 20560887)) else (if q < 20649511 then (q == 20574515) else (if q < 20656652 then (q == 20649511) else (q == 20656652)))) else (if q < 20701131 then (if q < 20674594 then (q == 20670321) else (q == 20674594)) else (if q < 20707347 then (q == 20701131) else (if q < 20709957 then (q == 20707347) else (q == 20709957)))))))) else (if q < 21415496 then (if q < 21049923 then (if q < 20912893 then (if q < 20802976 then (if q < 20784815 then (if q < 20777278 then (q == 20735226) else (q == 20777278)) else (if q < 20802924 then (q == 20784815) else (q == 20802924))) else (if q < 20845195 then (if q < 20806320 then (q == 20802976) else (q == 20806320)) else (if q < 20894028 then (q == 20845195) else (if q < 20896458 then (q == 20894028) else (q == 20896458))))) else (if q < 20971317 then (if q < 20938280 then (if q < 20930743 then (q == 20912893) else (q == 20930743)) else (if q < 20957055 then (q == 20938280) else (if q < 20963588 then (q == 20957055) else (q == 20963588)))) else (if q < 21003462 then (if q < 21000154 then (q == 20971317) else (q == 21000154)) else (if q < 21034272 then (q == 21003462) else (if q < 21041941 then (q == 21034272) else (q == 21041941)))))) else (if q < 21195406 then (if q < 21110048 then (if q < 21080751 then (if q < 21065757 then (q == 21049923) else (q == 21065757)) else (if q < 21107438 then (q == 21080751) else (q == 21107438))) else (if q < 21122489 then (if q < 21111561 then (q == 21110048) else (q == 21111561)) else (if q < 21151154 then (q == 21122489) else (if q < 21170755 then (q == 21151154) else (q == 21170755))))) else (if q < 21296729 then (if q < 21260588 then (if q < 21231923 then (q == 21195406) else (q == 21231923)) else (if q < 21262733 then (q == 21260588) else (if q < 21291398 then (q == 21262733) else (q == 21291398)))) else (if q < 21310389 then (if q < 21306794 then (q == 21296729) else (q == 21306794)) else (if q < 21321998 then (q == 21310389) else (if q < 21374018 then (q == 21321998) else (q == 21374018))))))) else (if q < 21747689 then (if q < 21550459 then (if q < 21450633 then (if q < 21432998 then (if q < 21419823 then (q == 21415496) else (q == 21419823)) else (if q < 21440579 then (q == 21432998) else (q == 21440579))) else (if q < 21524813 then (if q < 21460259 then (q == 21450633) else (q == 21460259)) else (if q < 21525190 then (q == 21524813) else (if q < 21532350 then (q == 21525190) else (q == 21532350))))) else (if q < 21660428 then (if q < 21568961 then (if q < 21553855 then (q == 21550459) else (q == 21553855)) else (if q < 21640920 then (q == 21568961) else (if q < 21641563 then (q == 21640920) else (q == 21641563)))) else (if q < 21678278 then (if q < 21669040 then (q == 21660428) else (q == 21669040)) else (if q < 21685815 then (q == 21678278) else (if q < 21713090 then (q == 21685815) else (q == 21713090)))))) else (if q < 21861997 then (if q < 21781164 then (if q < 21750997 then (if q < 21750354 then (q == 21747689) else (q == 21750354)) else (if q < 21752563 then (q == 21750997) else (q == 21752563))) else (if q < 21797203 then (if q < 21781807 then (q == 21781164) else (q == 21781807)) else (if q < 21825868 then (q == 21797203) else (if q < 21857583 then (q == 21825868) else (q == 21857583))))) else (if q < 21979333 then (if q < 21892807 then (if q < 21868967 then (q == 21861997) else (q == 21868967)) else (if q < 21925281 then (q == 21892807) else (if q < 21950668 then (q == 21925281) else (q == 21950668)))) else (if q < 22022432 then (if q < 22008804 then (q == 21979333) else (q == 22008804)) else (if q < 22043621 then (q == 22022432) else (if q < 22044264 then (q == 22043621) else (q == 22044264)))))))))) else (if q < 24639807 then (if q < 23276203 then (if q < 22644696 then (if q < 22391065 then (if q < 22165034 then (if q < 22079412 then (if q < 22068890 then (if q < 22057924 then (q == 22054329) else (q == 22057924)) else (if q < 22071500 then (q == 22068890) else (q == 22071500))) else (if q < 22122511 then (if q < 22118238 then (q == 22079412) else (q == 22118238)) else (if q < 22149048 then (q == 22122511) else (if q < 22155264 then (q == 22149048) else (q == 22155264))))) else (if q < 22198168 then (if q < 22180533 then (if q < 22167358 then (q == 22165034) else (q == 22167358)) else (if q < 22183143 then (q == 22180533) else (if q < 22188114 then (q == 22183143) else (q == 22188114)))) else (if q < 22293112 then (if q < 22207794 then (q == 22198168) else (q == 22207794)) else (if q < 22318499 then (q == 22293112) else (if q < 22388455 then (q == 22318499) else (q == 22388455)))))) else (if q < 22513674 then (if q < 22427277 then (if q < 22411505 then (if q < 22404972 then (q == 22391065) else (q == 22404972)) else (if q < 22419234 then (q == 22411505) else (q == 22419234))) else (if q < 22460625 then (if q < 22444355 then (q == 22427277) else (q == 22444355)) else (if q < 22497889 then (q == 22460625) else (if q < 22500499 then (q == 22497889) else (q == 22500499))))) else (if q < 22555355 then (if q < 22528699 then (if q < 22528668 then (q == 22513674) else (q == 22528668)) else (if q < 22531309 then (q == 22528699) else (if q < 22544738 then (q == 22531309) else (q == 22544738)))) else (if q < 22580742 then (if q < 22559478 then (q == 22555355) else (q == 22559478)) else (if q < 22616502 then (q == 22580742) else (if q < 22637159 then (q == 22616502) else (q == 22637159))))))) else (if q < 22870046 then (if q < 22769967 then (if q < 22746593 then (if q < 22672816 then (if q < 22653308 then (q == 22644696) else (q == 22653308)) else (if q < 22698203 then (q == 22672816) else (q == 22698203))) else (if q < 22756339 then (if q < 22754130 then (q == 22746593) else (q == 22754130)) else (if q < 22762742 then (q == 22756339) else (if q < 22769915 then (q == 22762742) else (q == 22769915))))) else (if q < 22793766 then (if q < 22784940 then (if q < 22777403 then (q == 22769967) else (q == 22777403)) else (if q < 22791156 then (q == 22784940) else (if q < 22793552 then (q == 22791156) else (q == 22793552)))) else (if q < 22821935 then (if q < 22819035 then (q == 22793766) else (q == 22819035)) else (if q < 22847204 then (q == 22821935) else (if q < 22865773 then (q == 22847204) else (q == 22865773)))))) else (if q < 23152507 then (if q < 23047397 then (if q < 22980267 then (if q < 22896583 then (q == 22870046) else (q == 22896583)) else (if q < 23039860 then (q == 22980267) else (q == 23039860))) else (if q < 23081278 then (if q < 23056009 then (q == 23047397) else (q == 23056009)) else (if q < 23089480 then (q == 23081278) else (if q < 23133732 then (q == 23089480) else (q == 23133732))))) else (if q < 23191247 then (if q < 23166769 then (if q < 23159040 then (q == 23152507) else (q == 23159040)) else (if q < 23174812 then (q == 23166769) else (if q < 23177422 then (q == 23174812) else (q == 23177422)))) else (if q < 23198914 then (if q < 23193857 then (q == 23191247) else (q == 23193857)) else (if q < 23229724 then (q == 23198914) else (if q < 23273785 then (q == 23229724) else (q == 23273785)))))))) else (if q < 23963748 then (if q < 23569470 then (if q < 23417624 then (if q < 23307013 then (if q < 23302890 then (if q < 23277380 then (q == 23276203) else (q == 23277380)) else (if q < 23305500 then (q == 23302890) else (q == 23305500))) else (if q < 23330887 then (if q < 23328277 then (q == 23307013) else (q == 23328277)) else (if q < 23386814 then (q == 23330887) else (if q < 23400843 then (q == 23386814) else (q == 23400843))))) else (if q < 23510277 then (if q < 23431053 then (if q < 23427250 then (q == 23417624) else (q == 23427250)) else (if q < 23492181 then (q == 23431053) else (if q < 23505841 then (q == 23492181) else (q == 23505841)))) else (if q < 23517450 then (if q < 23516807 then (q == 23510277) else (q == 23516807)) else (if q < 23527329 then (q == 23517450) else (if q < 23541087 then (q == 23527329) else (q == 23541087)))))) else (if q < 23797328 then (if q < 23646085 then (if q < 23615275 then (if q < 23584518 then (q == 23569470) else (q == 23584518)) else (if q < 23636031 then (q == 23615275) else (q == 23636031))) else (if q < 23680081 then (if q < 23657084 then (q == 23646085) else (q == 23657084)) else (if q < 23764194 then (q == 23680081) else (if q < 23766518 then (q == 23764194) else (q == 23766518))))) else (if q < 23892272 then (if q < 23836372 then (if q < 23803544 then (q == 23797328) else (q == 23803544)) else (if q < 23841483 then (q == 23836372) else (if q < 23854314 then (q == 23841483) else (q == 23854314)))) else (if q < 23917659 then (if q < 23908542 then (q == 23892272) else (q == 23908542)) else (if q < 23941392 then (q == 23917659) else (if q < 23945806 then (q == 23941392) else (q == 23945806))))))) else (if q < 24257015 then (if q < 24092613 then (if q < 23994558 then (if q < 23976616 then (if q < 23969561 then (q == 23963748) else (q == 23969561)) else (if q < 23992655 then (q == 23976616) else (q == 23992655))) else (if q < 24021320 then (if q < 23994948 then (q == 23994558) else (q == 23994948)) else (if q < 24024915 then (q == 24021320) else (if q < 24059785 then (q == 24024915) else (q == 24059785))))) else (if q < 24180555 then (if q < 24146120 then (if q < 24134349 then (q == 24092613) else (q == 24134349)) else (if q < 24165159 then (q == 24146120) else (if q < 24174785 then (q == 24165159) else (q == 24174785)))) else (if q < 24203635 then (if q < 24202047 then (q == 24180555) else (q == 24202047)) else (if q < 24232857 then (q == 24203635) else (if q < 24239073 then (q == 24232857) else (q == 24239073)))))) else (if q < 24427402 then (if q < 24287158 then (if q < 24266952 then (if q < 24264342 then (q == 24257015) else (q == 24264342)) else (if q < 24274864 then (q == 24266952) else (q == 24274864))) else (if q < 24334020 then (if q < 24289768 then (q == 24287158) else (q == 24289768)) else (if q < 24396592 then (q == 24334020) else (if q < 24399202 then (q == 24396592) else (q == 24399202))))) else (if q < 24511729 then (if q < 24430012 then (if q < 24427616 then (q == 24427402) else (q == 24427616)) else (if q < 24495314 then (q == 24430012) else (if q < 24511086 then (q == 24495314) else (q == 24511086)))) else (if q < 24620299 then (if q < 24529195 then (q == 24511729) else (q == 24529195)) else (if q < 24622729 then (q == 24620299) else (if q < 24639164 then (q == 24622729) else (q == 24639164))))))))) else (if q < 26026268 then (if q < 25389309 then (if q < 25048269 then (if q < 24848760 then (if q < 24692469 then (if q < 24665194 then (if q < 24664551 then (q == 24639807) else (q == 24664551)) else (if q < 24689859 then (q == 24665194) else (q == 24689859))) else (if q < 24760543 then (if q < 24729733 then (q == 24692469) else (q == 24729733)) else (if q < 24776194 then (q == 24760543) else (if q < 24840148 then (q == 24776194) else (q == 24840148))))) else (if q < 24980392 then (if q < 24928090 then (if q < 24878970 then (q == 24848760) else (q == 24878970)) else (if q < 24949582 then (q == 24928090) else (if q < 24958194 then (q == 24949582) else (q == 24958194)))) else (if q < 25023000 then (if q < 24989004 then (q == 24980392) else (q == 24989004)) else (if q < 25032435 then (q == 25023000) else (if q < 25037303 then (q == 25032435) else (q == 25037303)))))) else (if q < 25258621 then (if q < 25177547 then (if q < 25105001 then (if q < 25081555 then (q == 25048269) else (q == 25081555)) else (if q < 25146737 then (q == 25105001) else (q == 25146737))) else (if q < 25242849 then (if q < 25214435 then (q == 25177547) else (q == 25214435)) else (if q < 25245245 then (q == 25242849) else (if q < 25251461 then (q == 25245245) else (q == 25251461))))) else (if q < 25289400 then (if q < 25261231 then (if q < 25259132 then (q == 25258621) else (q == 25259132)) else (if q < 25276730 then (q == 25261231) else (if q < 25278733 then (q == 25276730) else (q == 25278733)))) else (if q < 25367834 then (if q < 25302231 then (q == 25289400) else (q == 25302231)) else (if q < 25368566 then (q == 25367834) else (if q < 25386699 then (q == 25368566) else (q == 25386699))))))) else (if q < 25651552 then (if q < 25477268 then (if q < 25414696 then (if q < 25411665 then (if q < 25399376 then (q == 25389309) else (q == 25399376)) else (if q < 25412086 then (q == 25411665) else (q == 25412086))) else (if q < 25442475 then (if q < 25440004 then (q == 25414696) else (q == 25440004)) else (if q < 25442865 then (q == 25442475) else (if q < 25472832 then (q == 25442865) else (q == 25472832))))) else (if q < 25523474 then (if q < 25507702 then (if q < 25507325 then (q == 25477268) else (q == 25507325)) else (if q < 25508078 then (q == 25507702) else (if q < 25514862 then (q == 25508078) else (q == 25514862)))) else (if q < 25613076 then (if q < 25582266 then (q == 25523474) else (q == 25582266)) else (if q < 25624075 then (q == 25613076) else (if q < 25626505 then (q == 25624075) else (q == 25626505)))))) else (if q < 25764319 then (if q < 25676939 then (if q < 25661833 then (if q < 25660790 then (q == 25651552) else (q == 25660790)) else (if q < 25668327 then (q == 25661833) else (q == 25668327))) else (if q < 25730201 then (if q < 25704932 then (q == 25676939) else (q == 25704932)) else (if q < 25733509 then (q == 25730201) else (if q < 25735075 then (q == 25733509) else (q == 25735075))))) else (if q < 25875319 then (if q < 25779970 then (if q < 25770535 then (q == 25764319) else (q == 25770535)) else (if q < 25844509 then (q == 25779970) else (if q < 25852536 then (q == 25844509) else (q == 25852536)))) else (if q < 25959646 then (if q < 25875533 then (q == 25875319) else (q == 25875533)) else (if q < 25961970 then (q == 25959646) else (if q < 25992780 then (q == 25961970) else (q == 25992780)))))))) else (if q < 26724480 then (if q < 26401090 then (if q < 26190010 then (if q < 26113111 then (if q < 26036935 then (if q < 26026776 then (q == 26026268) else (q == 26026776)) else (if q < 26049766 then (q == 26036935) else (q == 26049766))) else (if q < 26147546 then (if q < 26137776 then (q == 26113111) else (q == 26137776)) else (if q < 26159200 then (q == 26147546) else (if q < 26170626 then (q == 26159200) else (q == 26170626))))) else (if q < 26301011 then (if q < 26255237 then (if q < 26190400 then (q == 26190010) else (q == 26190400)) else (if q < 26271009 then (q == 26255237) else (if q < 26291121 then (q == 26271009) else (q == 26291121)))) else (if q < 26373577 then (if q < 26370967 then (q == 26301011) else (q == 26370967)) else (if q < 26376007 then (q == 26373577) else (if q < 26399087 then (q == 26376007) else (q == 26399087)))))) else (if q < 26513821 then (if q < 26482610 then (if q < 26452467 then (if q < 26424474 then (q == 26401090) else (q == 26424474)) else (if q < 26480401 then (q == 26452467) else (q == 26480401))) else (if q < 26485220 then (if q < 26483011 then (q == 26482610) else (q == 26483011)) else (if q < 26496186 then (q == 26485220) else (if q < 26511211 then (q == 26496186) else (q == 26511211))))) else (if q < 26622854 then (if q < 26529472 then (if q < 26527250 then (q == 26513821) else (q == 26527250)) else (if q < 26592044 then (q == 26529472) else (if q < 26594654 then (q == 26592044) else (q == 26594654)))) else (if q < 26680715 then (if q < 26625464 then (q == 26622854) else (q == 26625464)) else (if q < 26706538 then (q == 26680715) else (if q < 26707049 then (q == 26706538) else (q == 26707049))))))) else (if q < 27116244 then (if q < 26885311 then (if q < 26816483 then (if q < 26776278 then (if q < 26773668 then (q == 26724480) else (q == 26773668)) else (if q < 26815751 then (q == 26776278) else (q == 26815751))) else (if q < 26852558 then (if q < 26847293 then (q == 26816483) else (q == 26847293)) else (if q < 26860003 then (q == 26852558) else (if q < 26877945 then (q == 26860003) else (q == 26877945))))) else (if q < 26962779 then (if q < 26895081 then (if q < 26887921 then (q == 26885311) else (q == 26887921)) else (if q < 26925185 then (q == 26895081) else (if q < 26955995 then (q == 26925185) else (q == 26955995)))) else (if q < 27048546 then (if q < 27038656 then (q == 26962779) else (q == 27038656)) else (if q < 27071992 then (q == 27048546) else (if q < 27109750 then (q == 27071992) else (q == 27109750)))))) else (if q < 27218452 then (if q < 27149281 then (if q < 27135019 then (if q < 27121112 then (q == 27116244) else (q == 27121112)) else (if q < 27148625 then (q == 27135019) else (q == 27148625))) else (if q < 27159934 then (if q < 27157324 then (q == 27149281) else (q == 27157324)) else (if q < 27181426 then (q == 27159934) else (if q < 27212236 then (q == 27181426) else (q == 27212236))))) else (if q < 27289525 then (if q < 27243721 then (if q < 27230546 then (q == 27218452) else (q == 27230546)) else (if q < 27258715 then (q == 27243721) else (if q < 27261356 then (q == 27258715) else (q == 27261356)))) else (if q < 27313399 then (if q < 27310789 then (q == 27289525) else (q == 27310789)) else (if q < 27383355 then (q == 27313399) else (if q < 27413478 then (q == 27383355) else (q == 27413478))))))))))) else (if q < 36305968 then (if q < 31577340 then (if q < 29394598 then (if q < 28325862 then (if q < 27863779 then (if q < 27594828 then (if q < 27492789 then (if q < 27474693 then (if q < 27474185 then (q == 27454584) else (q == 27474185)) else (if q < 27490465 then (q == 27474693) else (q == 27490465))) else (if q < 27523813 then (if q < 27523599 then (q == 27492789) else (q == 27523599)) else (if q < 27551982 then (q == 27523813) else (if q < 27564018 then (q == 27551982) else (q == 27564018))))) else (if q < 27718926 then (if q < 27625428 then (if q < 27618543 then (q == 27594828) else (q == 27618543)) else (if q < 27643930 then (q == 27625428) else (if q < 27710314 then (q == 27643930) else (q == 27710314)))) else (if q < 27818884 then (if q < 27786056 then (q == 27718926) else (q == 27786056)) else (if q < 27819527 then (q == 27818884) else (if q < 27857285 then (q == 27819527) else (q == 27857285)))))) else (if q < 28128632 then (if q < 27928961 then (if q < 27907469 then (if q < 27872391 then (q == 27863779) else (q == 27872391)) else (if q < 27928318 then (q == 27907469) else (q == 27928318))) else (if q < 27959771 then (if q < 27959128 then (q == 27928961) else (q == 27959128)) else (if q < 27975167 then (q == 27959771) else (if q < 28060934 then (q == 27975167) else (q == 28060934))))) else (if q < 28222228 then (if q < 28161013 then (if q < 28129298 then (q == 28128632) else (q == 28129298)) else (if q < 28172397 then (q == 28161013) else (if q < 28221585 then (q == 28172397) else (q == 28221585)))) else (if q < 28257376 then (if q < 28238000 then (q == 28222228) else (q == 28238000)) else (if q < 28258112 then (q == 28257376) else (if q < 28282763 then (q == 28258112) else (q == 28282763))))))) else (if q < 28758706 then (if q < 28569029 then (if q < 28391465 then (if q < 28366078 then (if q < 28342998 then (q == 28325862) else (q == 28342998)) else (if q < 28374930 then (q == 28366078) else (q == 28374930))) else (if q < 28494241 then (if q < 28486573 then (q == 28391465) else (q == 28486573)) else (if q < 28496463 then (q == 28494241) else (if q < 28566419 then (q == 28496463) else (q == 28566419))))) else (if q < 28678463 then (if q < 28605241 then (if q < 28596542 then (q == 28569029) else (q == 28596542)) else (if q < 28647706 then (q == 28605241) else (if q < 28675853 then (q == 28647706) else (q == 28675853)))) else (if q < 28709273 then (if q < 28706663 then (q == 28678463) else (q == 28706663)) else (if q < 28722702 then (q == 28709273) else (if q < 28747785 then (q == 28722702) else (q == 28747785)))))) else (if q < 29073345 then (if q < 28940706 then (if q < 28876167 then (if q < 28831272 then (q == 28758706) else (q == 28831272)) else (if q < 28919932 then (q == 28876167) else (q == 28919932))) else (if q < 28971516 then (if q < 28969120 then (q == 28940706) else (q == 28969120)) else (if q < 28971730 then (q == 28971516) else (if q < 29005647 then (q == 28971730) else (q == 29005647))))) else (if q < 29243743 then (if q < 29122465 then (if q < 29073397 then (q == 29073345) else (q == 29073397)) else (if q < 29233973 then (q == 29122465) else (if q < 29241133 then (q == 29233973) else (q == 29241133)))) else (if q < 29352776 then (if q < 29350346 then (q == 29243743) else (q == 29350346)) else (if q < 29355386 then (q == 29352776) else (if q < 29380469 then (q == 29355386) else (q == 29380469)))))))) else (if q < 30341921 then (if q < 29839382 then (if q < 29580810 then (if q < 29497287 then (if q < 29459780 then (if q < 29397208 then (q == 29394598) else (q == 29397208)) else (if q < 29490590 then (q == 29459780) else (q == 29490590))) else (if q < 29508851 then (if q < 29506241 then (q == 29497287) else (q == 29506241)) else (if q < 29577215 then (q == 29508851) else (if q < 29578807 then (q == 29577215) else (q == 29578807))))) else (if q < 29719051 then (if q < 29685917 then (if q < 29608930 then (q == 29580810) else (q == 29608930)) else (if q < 29688241 then (q == 29685917) else (if q < 29690244 then (q == 29688241) else (q == 29690244)))) else (if q < 29730680 then (if q < 29721054 then (q == 29719051) else (q == 29721054)) else (if q < 29753047 then (q == 29730680) else (if q < 29820880 then (q == 29753047) else (q == 29820880)))))) else (if q < 30128004 then (if q < 29991278 then (if q < 29981508 then (if q < 29942158 then (q == 29839382) else (q == 29942158)) else (if q < 29983511 then (q == 29981508) else (q == 29983511))) else (if q < 30019447 then (if q < 30008780 then (q == 29991278) else (q == 30008780)) else (if q < 30032278 then (q == 30019447) else (if q < 30095623 then (q == 30032278) else (q == 30095623))))) else (if q < 30195702 then (if q < 30144743 then (if q < 30141712 then (q == 30128004) else (q == 30141712)) else (if q < 30172522 then (q == 30144743) else (if q < 30172912 then (q == 30172522) else (q == 30172912)))) else (if q < 30253521 then (if q < 30244822 then (q == 30195702) else (q == 30244822)) else (if q < 30324750 then (q == 30253521) else (if q < 30328345 then (q == 30324750) else (q == 30328345))))))) else (if q < 30943237 then (if q < 30689050 then (if q < 30453564 then (if q < 30434979 then (if q < 30406986 then (q == 30341921) else (q == 30406986)) else (if q < 30437779 then (q == 30434979) else (q == 30437779))) else (if q < 30478215 then (if q < 30468589 then (q == 30453564) else (q == 30468589)) else (if q < 30570382 then (q == 30478215) else (if q < 30593198 then (q == 30570382) else (q == 30593198))))) else (if q < 30798263 then (if q < 30702632 then (if q < 30689693 then (q == 30689050) else (q == 30689693)) else (if q < 30731046 then (q == 30702632) else (if q < 30733442 then (q == 30731046) else (q == 30733442)))) else (if q < 30843158 then (if q < 30842515 then (q == 30798263) else (q == 30842515)) else (if q < 30907697 then (q == 30843158) else (if q < 30938507 then (q == 30907697) else (q == 30938507)))))) else (if q < 31436585 then (if q < 31131137 then (if q < 31021168 then (if q < 30995899 then (q == 30943237) else (q == 30995899)) else (if q < 31089456 then (q == 31021168) else (q == 31089456))) else (if q < 31340733 then (if q < 31200964 then (q == 31131137) else (q == 31200964)) else (if q < 31351699 then (q == 31340733) else (if q < 31354309 then (q == 31351699) else (q == 31354309))))) else (if q < 31464278 then (if q < 31439195 then (if q < 31437096 then (q == 31436585) else (q == 31437096)) else (if q < 31450167 then (q == 31439195) else (if q < 31456697 then (q == 31450167) else (q == 31456697)))) else (if q < 31545798 then (if q < 31480977 then (q == 31464278) else (q == 31480977)) else (if q < 31546530 then (q == 31545798) else (if q < 31575921 then (q == 31546530) else (q == 31575921))))))))) else (if q < 33827243 then (if q < 32786441 then (if q < 32178963 then (if q < 31839797 then (if q < 31686042 then (if q < 31592660 then (if q < 31590050 then (q == 31577340) else (q == 31590050)) else (if q < 31655232 then (q == 31592660) else (q == 31655232))) else (if q < 31701438 then (if q < 31692739 then (q == 31686042) else (q == 31692739)) else (if q < 31743434 then (q == 31701438) else (if q < 31776262 then (q == 31743434) else (q == 31776262))))) else (if q < 31948499 then (if q < 31885696 then (if q < 31854903 then (q == 31839797) else (q == 31854903)) else (if q < 31916506 then (q == 31885696) else (if q < 31927505 then (q == 31916506) else (q == 31927505)))) else (if q < 32067749 then (if q < 32036939 then (q == 31948499) else (q == 32036939)) else (if q < 32101844 then (q == 32067749) else (if q < 32143525 then (q == 32101844) else (q == 32143525)))))) else (if q < 32474056 then (if q < 32330206 then (if q < 32211813 then (if q < 32204232 then (q == 32178963) else (q == 32204232)) else (if q < 32220512 then (q == 32211813) else (q == 32220512))) else (if q < 32448973 then (if q < 32373977 then (q == 32330206) else (q == 32373977)) else (if q < 32450976 then (q == 32448973) else (if q < 32469085 then (q == 32450976) else (q == 32469085))))) else (if q < 32602438 then (if q < 32537373 then (if q < 32476666 then (q == 32474056) else (q == 32476666)) else (if q < 32560189 then (q == 32537373) else (if q < 32579054 then (q == 32560189) else (q == 32579054)))) else (if q < 32669623 then (if q < 32604441 then (q == 32602438) else (q == 32604441)) else (if q < 32677007 then (q == 32669623) else (if q < 32700433 then (q == 32677007) else (q == 32700433))))))) else (if q < 33375422 then (if q < 33055909 then (if q < 32898084 then (if q < 32799616 then (if q < 32788650 then (q == 32786441) else (q == 32788650)) else (if q < 32817251 then (q == 32799616) else (q == 32817251))) else (if q < 32928894 then (if q < 32902444 then (q == 32898084) else (q == 32902444)) else (if q < 32962890 then (q == 32928894) else (if q < 32988159 then (q == 32962890) else (q == 32988159))))) else (if q < 33216620 then (if q < 33104977 then (if q < 33079708 then (q == 33055909) else (q == 33079708)) else (if q < 33191351 then (q == 33104977) else (if q < 33198511 then (q == 33191351) else (q == 33198511)))) else (if q < 33307724 then (if q < 33224201 then (q == 33216620) else (q == 33224201)) else (if q < 33326589 then (q == 33307724) else (if q < 33351976 then (q == 33326589) else (q == 33351976)))))) else (if q < 33549761 then (if q < 33463364 then (if q < 33424542 then (if q < 33417158 then (q == 33375422) else (q == 33417158)) else (if q < 33447968 then (q == 33424542) else (q == 33447968))) else (if q < 33515666 then (if q < 33484856 then (q == 33463364) else (q == 33484856)) else (if q < 33533976 then (q == 33515666) else (if q < 33547151 then (q == 33533976) else (q == 33547151))))) else (if q < 33668429 then (if q < 33591442 then (if q < 33564786 then (q == 33549761) else (q == 33564786)) else (if q < 33616829 then (q == 33591442) else (if q < 33659730 then (q == 33616829) else (q == 33659730)))) else (if q < 33778123 then (if q < 33710425 then (q == 33668429) else (q == 33710425)) else (if q < 33803392 then (q == 33778123) else (if q < 33821894 then (q == 33803392) else (q == 33821894)))))))) else (if q < 35071968 then (if q < 34569429 then (if q < 34310857 then (if q < 34210899 then (if q < 34110516 then (if q < 33921973 then (q == 33827243) else (q == 33921973)) else (if q < 34122957 then (q == 34110516) else (q == 34122957))) else (if q < 34232391 then (if q < 34227334 then (q == 34210899) else (q == 34227334)) else (if q < 34263201 then (q == 34232391) else (if q < 34307262 then (q == 34263201) else (q == 34307262))))) else (if q < 34436076 then (if q < 34364364 then (if q < 34338977 then (q == 34310857) else (q == 34338977)) else (if q < 34415964 then (q == 34364364) else (if q < 34420291 then (q == 34415964) else (q == 34420291)))) else (if q < 34460727 then (if q < 34451101 then (q == 34436076) else (q == 34451101)) else (if q < 34525658 then (q == 34460727) else (if q < 34552894 then (q == 34525658) else (q == 34552894)))))) else (if q < 34797671 then (if q < 34672118 then (if q < 34646428 then (if q < 34643998 then (q == 34569429) else (q == 34643998)) else (if q < 34669508 then (q == 34646428) else (q == 34669508))) else (if q < 34753432 then (if q < 34713558 then (q == 34672118) else (q == 34713558)) else (if q < 34755641 then (q == 34753432) else (if q < 34784242 then (q == 34755641) else (q == 34784242))))) else (if q < 34925749 then (if q < 34865075 then (if q < 34799893 then (q == 34797671) else (q == 34799893)) else (if q < 34872459 then (q == 34865075) else (if q < 34895885 then (q == 34872459) else (q == 34895885)))) else (if q < 34981893 then (if q < 34951136 then (q == 34925749) else (q == 34951136)) else (if q < 35012703 then (q == 34981893) else (if q < 35046699 then (q == 35012703) else (q == 35046699))))))) else (if q < 35700638 then (if q < 35463489 then (if q < 35300429 then (if q < 35183611 then (if q < 35158342 then (q == 35071968) else (q == 35158342)) else (if q < 35275160 then (q == 35183611) else (q == 35275160))) else (if q < 35391533 then (if q < 35323245 then (q == 35300429) else (q == 35323245)) else (if q < 35430355 then (q == 35391533) else (if q < 35432679 then (q == 35430355) else (q == 35432679))))) else (if q < 35583820 then (if q < 35531777 then (if q < 35500967 then (q == 35463489) else (q == 35500967)) else (if q < 35547173 then (q == 35531777) else (if q < 35558433 then (q == 35547173) else (q == 35558433)))) else (if q < 35656386 then (if q < 35653776 then (q == 35583820) else (q == 35653776)) else (if q < 35658816 then (q == 35656386) else (if q < 35675251 then (q == 35658816) else (q == 35675251)))))) else (if q < 35868208 then (if q < 35765820 then (if q < 35758774 then (if q < 35725946 then (q == 35700638) else (q == 35725946)) else (if q < 35763210 then (q == 35758774) else (q == 35763210))) else (if q < 35794234 then (if q < 35794020 then (q == 35765820) else (q == 35794020)) else (if q < 35796630 then (q == 35794234) else (if q < 35812281 then (q == 35796630) else (q == 35812281))))) else (if q < 36161475 then (if q < 36056477 then (if q < 35899018 then (q == 35868208) else (q == 35899018)) else (if q < 36059087 then (q == 36056477) else (if q < 36084356 then (q == 36059087) else (q == 36084356)))) else (if q < 36194325 then (if q < 36177890 then (q == 36161475) else (q == 36177890)) else (if q < 36245588 then (q == 36194325) else (if q < 36294708 then (q == 36245588) else (q == 36294708)))))))))) else (if q < 42244211 then (if q < 38677407 then (if q < 37518697 then (if q < 36979694 then (if q < 36544165 then (if q < 36422786 then (if q < 36399053 then (if q < 36331355 then (q == 36305968) else (q == 36331355)) else (if q < 36403921 then (q == 36399053) else (q == 36403921))) else (if q < 36506309 then (if q < 36448173 then (q == 36422786) else (q == 36448173)) else (if q < 36513355 then (q == 36506309) else (if q < 36519885 then (q == 36513355) else (q == 36519885))))) else (if q < 36839450 then (if q < 36646553 then (if q < 36615743 then (q == 36544165) else (q == 36615743)) else (if q < 36771162 then (q == 36646553) else (if q < 36806622 then (q == 36771162) else (q == 36806622)))) else (if q < 36909010 then (if q < 36880596 then (q == 36839450) else (q == 36880596)) else (if q < 36911406 then (q == 36909010) else (if q < 36948884 then (q == 36911406) else (q == 36948884)))))) else (if q < 37242151 then (if q < 37173863 then (if q < 37101693 then (if q < 36993123 then (q == 36979694) else (q == 36993123)) else (if q < 37146588 then (q == 37101693) else (q == 37146588))) else (if q < 37206713 then (if q < 37181023 then (q == 37173863) else (q == 37181023)) else (if q < 37211127 then (q == 37206713) else (if q < 37241937 then (q == 37211127) else (q == 37241937))))) else (if q < 37407054 then (if q < 37290236 then (if q < 37267420 then (q == 37242151) else (q == 37267420)) else (if q < 37334488 then (q == 37290236) else (if q < 37399670 then (q == 37334488) else (q == 37399670)))) else (if q < 37504394 then (if q < 37430480 then (q == 37407054) else (q == 37430480)) else (if q < 37514164 then (q == 37504394) else (if q < 37516488 then (q == 37514164) else (q == 37516488))))))) else (if q < 37989472 then (if q < 37692937 then (if q < 37625807 then (if q < 37532273 then (if q < 37529663 then (q == 37518697) else (q == 37529663)) else (if q < 37547298 then (q == 37532273) else (q == 37547298))) else (if q < 37642242 then (if q < 37628131 then (q == 37625807) else (q == 37628131)) else (if q < 37658941 then (q == 37642242) else (if q < 37667629 then (q == 37658941) else (q == 37667629))))) else (if q < 37851838 then (if q < 37779272 then (if q < 37742625 then (q == 37692937) else (q == 37742625)) else (if q < 37809755 then (q == 37779272) else (if q < 37849228 then (q == 37809755) else (q == 37849228)))) else (if q < 37921398 then (if q < 37896090 then (q == 37851838) else (q == 37896090)) else (if q < 37958662 then (q == 37921398) else (if q < 37961272 then (q == 37958662) else (q == 37961272)))))) else (if q < 38279808 then (if q < 38214903 then (if q < 38105469 then (if q < 37992082 then (q == 37989472) else (q == 37992082)) else (if q < 38193411 then (q == 38105469) else (q == 38193411))) else (if q < 38251929 then (if q < 38245713 then (q == 38214903) else (q == 38245713)) else (if q < 38254539 then (q == 38251929) else (if q < 38261699 then (q == 38254539) else (q == 38261699))))) else (if q < 38523942 then (if q < 38389777 then (if q < 38346876 then (q == 38279808) else (q == 38346876)) else (if q < 38415164 then (q == 38389777) else (if q < 38508170 then (q == 38415164) else (q == 38508170)))) else (if q < 38628940 then (if q < 38526552 then (q == 38523942) else (q == 38526552)) else (if q < 38652020 then (q == 38628940) else (if q < 38654630 then (q == 38652020) else (q == 38654630)))))))) else (if q < 40386433 then (if q < 39514289 then (if q < 39140854 then (if q < 38847587 then (if q < 38738153 then (if q < 38680017 then (q == 38677407) else (q == 38680017)) else (if q < 38782405 then (q == 38738153) else (q == 38782405))) else (if q < 38878397 then (if q < 38854971 then (q == 38847587) else (q == 38854971)) else (if q < 38964405 then (q == 38878397) else (if q < 38995215 then (q == 38964405) else (q == 38995215))))) else (if q < 39376475 then (if q < 39274087 then (if q < 39257672 then (q == 39140854) else (q == 39257672)) else (if q < 39291589 then (q == 39274087) else (if q < 39374045 then (q == 39291589) else (q == 39374045)))) else (if q < 39427552 then (if q < 39402165 then (q == 39376475) else (q == 39402165)) else (if q < 39483479 then (q == 39427552) else (if q < 39485688 then (q == 39483479) else (q == 39485688)))))) else (if q < 39776746 then (if q < 39625932 then (if q < 39595122 then (if q < 39529940 then (q == 39514289) else (q == 39529940)) else (if q < 39602506 then (q == 39595122) else (q == 39602506))) else (if q < 39709616 then (if q < 39641328 then (q == 39625932) else (q == 39641328)) else (if q < 39711940 then (q == 39709616) else (if q < 39742750 then (q == 39711940) else (q == 39742750))))) else (if q < 40005207 then (if q < 39863081 then (if q < 39794793 then (q == 39776746) else (q == 39794793)) else (if q < 39888389 then (q == 39863081) else (if q < 39971859 then (q == 39888389) else (q == 39971859)))) else (if q < 40160402 then (if q < 40125324 then (q == 40005207) else (q == 40125324)) else (if q < 40277220 then (q == 40160402) else (if q < 40313867 then (q == 40277220) else (q == 40313867))))))) else (if q < 41375398 then (if q < 40739506 then (if q < 40495867 then (if q < 40413946 then (if q < 40388863 then (q == 40386433) else (q == 40388863)) else (if q < 40430685 then (q == 40413946) else (q == 40430685))) else (if q < 40542328 then (if q < 40526677 then (q == 40495867) else (q == 40526677)) else (if q < 40719394 then (q == 40542328) else (if q < 40722004 then (q == 40719394) else (q == 40722004))))) else (if q < 40931396 then (if q < 40821962 then (if q < 40789134 then (q == 40739506) else (q == 40789134)) else (if q < 40872859 then (q == 40821962) else (if q < 40875469 then (q == 40872859) else (q == 40875469)))) else (if q < 40975635 then (if q < 40962206 then (q == 40931396) else (q == 40962206)) else (if q < 41129100 then (q == 40975635) else (if q < 41224663 then (q == 41129100) else (q == 41224663)))))) else (if q < 41834350 then (if q < 41678931 then (if q < 41569497 then (if q < 41487041 then (q == 41375398) else (q == 41487041)) else (if q < 41608319 then (q == 41569497) else (q == 41608319))) else (if q < 41725137 then (if q < 41709741 then (q == 41678931) else (q == 41709741)) else (if q < 41761784 then (q == 41725137) else (if q < 41831740 then (q == 41761784) else (q == 41831740))))) else (if q < 41971984 then (if q < 41878602 then (if q < 41861863 then (q == 41834350) else (q == 41861863)) else (if q < 41941174 then (q == 41878602) else (if q < 41943784 then (q == 41941174) else (q == 41943784)))) else (if q < 41974594 then (if q < 41972198 then (q == 41971984) else (q == 41972198)) else (if q < 42234441 then (q == 41974594) else (if q < 42237051 then (q == 42234441) else (q == 42237051))))))))) else (if q < 48275628 then (if q < 45181827 then (if q < 43692128 then (if q < 42626137 then (if q < 42472672 then (if q < 42387786 then (if q < 42355854 then (q == 42244211) else (q == 42355854)) else (if q < 42397676 then (q == 42387786) else (q == 42397676))) else (if q < 42509319 then (if q < 42497755 then (q == 42472672) else (q == 42497755)) else (if q < 42581885 then (q == 42509319) else (if q < 42609398 then (q == 42581885) else (q == 42609398))))) else (if q < 43256599 then (if q < 42722129 then (if q < 42691319 then (q == 42626137) else (q == 42691319)) else (if q < 42823315 then (q == 42722129) else (if q < 42984586 then (q == 42823315) else (q == 42984586)))) else (if q < 43510143 then (if q < 43410064 then (q == 43256599) else (q == 43410064)) else (if q < 43570850 then (q == 43510143) else (if q < 43593666 then (q == 43570850) else (q == 43593666)))))) else (if q < 44583238 then (if q < 43845593 then (if q < 43733910 then (if q < 43703100 then (q == 43692128) else (q == 43703100)) else (if q < 43835703 then (q == 43733910) else (q == 43835703))) else (if q < 43996367 then (if q < 43945672 then (q == 43845593) else (q == 43945672)) else (if q < 44354777 then (q == 43996367) else (if q < 44439663 then (q == 44354777) else (q == 44439663))))) else (if q < 44855371 then (if q < 44693207 then (if q < 44593128 then (q == 44583238) else (q == 44593128)) else (if q < 44701906 then (q == 44693207) else (if q < 44704516 then (q == 44701906) else (q == 44704516)))) else (if q < 44958060 then (if q < 44857981 then (q == 44855371) else (q == 44857981)) else (if q < 45041583 then (q == 44958060) else (if q < 45151017 then (q == 45041583) else (q == 45151017))))))) else (if q < 46617297 then (if q < 45789118 then (if q < 45477134 then (if q < 45452051 then (if q < 45444284 then (q == 45181827) else (q == 45444284)) else (if q < 45469553 then (q == 45452051) else (q == 45469553))) else (if q < 45677475 then (if q < 45605516 then (q == 45477134) else (q == 45605516)) else (if q < 45705595 then (q == 45677475) else (if q < 45786909 then (q == 45705595) else (q == 45786909))))) else (if q < 46080176 then (if q < 45817719 then (if q < 45802694 then (q == 45789118) else (q == 45802694)) else (if q < 45898552 then (q == 45817719) else (if q < 45929362 then (q == 45898552) else (q == 45929362)))) else (if q < 46463832 then (if q < 46191819 then (q == 46080176) else (q == 46191819)) else (if q < 46550229 then (q == 46463832) else (if q < 46591910 then (q == 46550229) else (q == 46591910)))))) else (if q < 47528093 then (if q < 46925051 then (if q < 46799297 then (if q < 46689863 then (q == 46617297) else (q == 46689863)) else (if q < 46830107 then (q == 46799297) else (q == 46830107))) else (if q < 47125392 then (if q < 47092564 then (q == 46925051) else (q == 47092564)) else (if q < 47234826 then (q == 47125392) else (if q < 47265636 then (q == 47234826) else (q == 47265636))))) else (if q < 47982361 then (if q < 47672586 then (if q < 47553362 then (q == 47528093) else (q == 47553362)) else (if q < 47872927 then (q == 47672586) else (if q < 47911749 then (q == 47872927) else (q == 47911749)))) else (if q < 48065214 then (if q < 48013171 then (q == 47982361) else (q == 48013171)) else (if q < 48137780 then (q == 48065214) else (if q < 48247214 then (q == 48137780) else (q == 48247214)))))))) else (if q < 51255007 then (if q < 49713494 then (if q < 48766288 then (if q < 48565750 then (if q < 48540481 then (if q < 48278024 then (q == 48275628) else (q == 48278024)) else (if q < 48547641 then (q == 48540481) else (q == 48547641))) else (if q < 48659284 then (if q < 48656854 then (q == 48565750) else (q == 48656854)) else (if q < 48675719 then (q == 48659284) else (if q < 48701106 then (q == 48675719) else (q == 48701106))))) else (if q < 49025559 then (if q < 48812749 then (if q < 48797098 then (q == 48766288) else (q == 48797098)) else (if q < 48885315 then (q == 48812749) else (if q < 48994749 then (q == 48885315) else (q == 48994749)))) else (if q < 49288016 then (if q < 49059555 then (q == 49025559) else (q == 49059555)) else (if q < 49560029 then (q == 49288016) else (if q < 49688107 then (q == 49560029) else (q == 49688107)))))) else (if q < 50245015 then (if q < 49995558 then (if q < 49881064 then (if q < 49771630 then (q == 49713494) else (q == 49771630)) else (if q < 49911874 then (q == 49881064) else (q == 49911874))) else (if q < 50149023 then (if q < 50104771 then (q == 49995558) else (q == 50104771)) else (if q < 50174331 then (q == 50149023) else (if q < 50214205 then (q == 50174331) else (q == 50214205))))) else (if q < 50896558 then (if q < 50532741 then (if q < 50507472 then (q == 50245015) else (q == 50507472)) else (if q < 50743093 then (q == 50532741) else (if q < 50852306 then (q == 50743093) else (q == 50852306)))) else (if q < 50992550 then (if q < 50961740 then (q == 50896558) else (q == 50961740)) else (if q < 51007946 then (q == 50992550) else (if q < 51161411 then (q == 51007946) else (q == 51161411))))))) else (if q < 53875937 then (if q < 52258140 then (if q < 51755481 then (if q < 51655098 then (if q < 51527020 then (q == 51255007) else (q == 51527020)) else (if q < 51680485 then (q == 51655098) else (q == 51680485))) else (if q < 51908946 then (if q < 51855439 then (q == 51755481) else (q == 51855439)) else (if q < 51964873 then (q == 51908946) else (if q < 51995683 then (q == 51964873) else (q == 51995683))))) else (if q < 52977261 then (if q < 52795261 then (if q < 52641796 then (q == 52258140) else (q == 52641796)) else (if q < 52867827 then (q == 52795261) else (if q < 52974937 then (q == 52867827) else (q == 52974937)))) else (if q < 53128402 then (if q < 53008071 then (q == 52977261) else (q == 53008071)) else (if q < 53270528 then (q == 53128402) else (if q < 53722472 then (q == 53270528) else (q == 53722472)))))) else (if q < 56836171 then (if q < 54944252 then (if q < 54834818 then (if q < 54725605 then (q == 53875937) else (q == 54725605)) else (if q < 54879070 then (q == 54834818) else (q == 54879070))) else (if q < 55237519 then (if q < 54975062 then (q == 54944252) else (q == 54975062)) else (if q < 55737993 then (q == 55237519) else (if q < 55891458 then (q == 55737993) else (q == 55891458))))) else (if q < 61247682 then (if q < 57858449 then (if q < 57704984 then (q == 56836171) else (q == 57704984)) else (if q < 57958528 then (q == 57858449) else (if q < 61138248 then (q == 57958528) else (q == 61138248)))) else (if q < 61540949 then (if q < 61278492 then (q == 61247682) else (q == 61278492)) else (if q < 64008414 then (q == 61540949) else (if q < 64161879 then (q == 64008414) else (q == 64161879))))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 247535153 17295624 hit4) (upCost.drop 0) 4 64916904 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan (hit4) (downCost.drop 16) 2 64161879 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan (hit4) (downCost.drop 16) 1 44629926 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan (hit4) (downCost.drop 15) 2 64161879 0 = false := by
  change scan (hit4) (19531953 :: downCost.drop 16) 2 64161879 0 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 16) 2 64161879 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan (hit4) (downCost.drop 15) 1 44929445 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan (hit4) (downCost.drop 14) 2 64161879 0 = false := by
  change scan (hit4) (19232434 :: downCost.drop 15) 2 64161879 0 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 15) 2 64161879 0
    (by decide) (by decide) down4Chunk2 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan (hit4) (downCost.drop 14) 1 45420898 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan (hit4) (downCost.drop 13) 2 64161879 0 = false := by
  change scan (hit4) (18740981 :: downCost.drop 14) 2 64161879 0 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 14) 2 64161879 0
    (by decide) (by decide) down4Chunk4 down4Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan (hit4) (downCost.drop 13) 1 45966234 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan (hit4) (downCost.drop 12) 2 64161879 0 = false := by
  change scan (hit4) (18195645 :: downCost.drop 13) 2 64161879 0 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 13) 2 64161879 0
    (by decide) (by decide) down4Chunk6 down4Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan (hit4) (downCost.drop 12) 1 46160640 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan (hit4) (downCost.drop 11) 2 64161879 0 = false := by
  change scan (hit4) (18001239 :: downCost.drop 12) 2 64161879 0 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 12) 2 64161879 0
    (by decide) (by decide) down4Chunk8 down4Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan (hit4) (downCost.drop 11) 1 47233891 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan (hit4) (downCost.drop 10) 2 64161879 0 = false := by
  change scan (hit4) (16927988 :: downCost.drop 11) 2 64161879 0 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 11) 2 64161879 0
    (by decide) (by decide) down4Chunk10 down4Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan (hit4) (downCost.drop 10) 1 47469827 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan (hit4) (downCost.drop 9) 2 64161879 0 = false := by
  change scan (hit4) (16692052 :: downCost.drop 10) 2 64161879 0 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 10) 2 64161879 0
    (by decide) (by decide) down4Chunk12 down4Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan (hit4) (downCost.drop 9) 1 47964204 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan (hit4) (downCost.drop 8) 2 64161879 0 = false := by
  change scan (hit4) (16197675 :: downCost.drop 9) 2 64161879 0 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 9) 2 64161879 0
    (by decide) (by decide) down4Chunk14 down4Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan (hit4) (downCost.drop 8) 1 48222957 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan (hit4) (downCost.drop 7) 2 64161879 0 = false := by
  change scan (hit4) (15938922 :: downCost.drop 8) 2 64161879 0 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 8) 2 64161879 0
    (by decide) (by decide) down4Chunk16 down4Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan (hit4) (downCost.drop 7) 1 49947458 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan (hit4) (downCost.drop 6) 2 64161879 0 = false := by
  change scan (hit4) (14214421 :: downCost.drop 7) 2 64161879 0 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 7) 2 64161879 0
    (by decide) (by decide) down4Chunk18 down4Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan (hit4) (downCost.drop 6) 1 51992683 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan (hit4) (downCost.drop 5) 2 64161879 0 = false := by
  change scan (hit4) (12169196 :: downCost.drop 6) 2 64161879 0 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 6) 2 64161879 0
    (by decide) (by decide) down4Chunk20 down4Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan (hit4) (downCost.drop 5) 1 52752118 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan (hit4) (downCost.drop 4) 2 64161879 0 = false := by
  change scan (hit4) (11409761 :: downCost.drop 5) 2 64161879 0 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 5) 2 64161879 0
    (by decide) (by decide) down4Chunk22 down4Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan (hit4) (downCost.drop 4) 1 53147204 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan (hit4) (downCost.drop 3) 2 64161879 0 = false := by
  change scan (hit4) (11014675 :: downCost.drop 4) 2 64161879 0 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 4) 2 64161879 0
    (by decide) (by decide) down4Chunk24 down4Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan (hit4) (downCost.drop 3) 1 53969025 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk28 : scan (hit4) (downCost.drop 2) 2 64161879 0 = false := by
  change scan (hit4) (10192854 :: downCost.drop 3) 2 64161879 0 = false
  exact scan_reassemble (hit4) 10192854 (downCost.drop 3) 2 64161879 0
    (by decide) (by decide) down4Chunk26 down4Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk29 : scan (hit4) (downCost.drop 2) 1 55283663 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk30 : scan (hit4) (downCost.drop 1) 2 64161879 0 = false := by
  change scan (hit4) (8878216 :: downCost.drop 2) 2 64161879 0 = false
  exact scan_reassemble (hit4) 8878216 (downCost.drop 2) 2 64161879 0
    (by decide) (by decide) down4Chunk28 down4Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk31 : scan (hit4) (downCost.drop 1) 1 55744471 8417408 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan (hit4) (downCost.drop 0) 2 64161879 0 = false := by
  change scan (hit4) (8417408 :: downCost.drop 1) 2 64161879 0 = false
  exact scan_reassemble (hit4) 8417408 (downCost.drop 1) 2 64161879 0
    (by decide) (by decide) down4Chunk30 down4Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 247535153 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 247535153 82212528 2 4 17295624 18050649 downCost upCost queries hit4 downOrder upOrder qBound
  · exact floor ([8417408,8878216] : List ℕ).toFinset downCost.toFinset 2 8878216 17295624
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1.H2 := SparseExchangePoints.answer
