import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def hit4 (q : ℕ) : Bool := (if q < 33271277 then (if q < 27035888 then (if q < 24482717 then (if q < 23476075 then (if q < 22917122 then (if q < 22728540 then (if q < 22553039 then (if q < 22484495 then (if q < 22481593 then (q == 22463651) else (q == 22481593)) else (if q < 22534302 then (q == 22484495) else (q == 22534302))) else (if q < 22596138 then (if q < 22580877 then (q == 22553039) else (q == 22580877)) else (if q < 22651691 then (q == 22596138) else (if q < 22723838 then (q == 22651691) else (q == 22723838))))) else (if q < 22798802 then (if q < 22748073 then (if q < 22729439 then (q == 22728540) else (q == 22729439)) else (if q < 22763334 then (q == 22748073) else (q == 22763334))) else (if q < 22874023 then (if q < 22809338 then (q == 22798802) else (q == 22809338)) else (if q < 22896635 then (q == 22874023) else (if q < 22899245 then (q == 22896635) else (q == 22899245)))))) else (if q < 23053376 then (if q < 22982725 then (if q < 22917982 then (if q < 22917339 then (q == 22917122) else (q == 22917339)) else (if q < 22976534 then (q == 22917982) else (q == 22976534))) else (if q < 23013504 then (if q < 22985666 then (q == 22982725) else (q == 22985666)) else (if q < 23027263 then (q == 23013504) else (if q < 23034800 then (q == 23027263) else (q == 23034800))))) else (if q < 23318807 then (if q < 23156465 then (if q < 23096475 then (q == 23053376) else (q == 23096475)) else (if q < 23232030 then (q == 23156465) else (if q < 23247578 then (q == 23232030) else (q == 23247578)))) else (if q < 23356895 then (if q < 23328412 then (q == 23318807) else (q == 23328412)) else (if q < 23417676 then (q == 23356895) else (if q < 23420617 then (q == 23417676) else (q == 23420617))))))) else (if q < 24000956 then (if q < 23761039 then (if q < 23664079 then (if q < 23529319 then (if q < 23496883 then (q == 23476075) else (q == 23496883)) else (if q < 23646137 then (q == 23529319) else (q == 23646137))) else (if q < 23664874 then (if q < 23664657 then (q == 23664079) else (q == 23664657)) else (if q < 23667484 then (q == 23664874) else (if q < 23695653 then (q == 23667484) else (q == 23695653))))) else (if q < 23911026 then (if q < 23886411 then (if q < 23836169 then (q == 23761039) else (q == 23836169)) else (if q < 23889313 then (q == 23886411) else (q == 23889313))) else (if q < 23929727 then (if q < 23929510 then (q == 23911026) else (q == 23929510)) else (if q < 23995113 then (q == 23929727) else (if q < 23998015 then (q == 23995113) else (q == 23998015)))))) else (if q < 24246719 then (if q < 24168152 then (if q < 24099608 then (if q < 24056509 then (q == 24000956) else (q == 24056509)) else (if q < 24165211 then (q == 24099608) else (q == 24165211))) else (if q < 24195990 then (if q < 24171755 then (q == 24168152) else (q == 24171755)) else (if q < 24225577 then (q == 24195990) else (if q < 24244418 then (q == 24225577) else (q == 24244418))))) else (if q < 24365899 then (if q < 24321940 then (if q < 24254256 then (q == 24246719) else (q == 24254256)) else (if q < 24331545 then (q == 24321940) else (if q < 24338951 then (q == 24331545) else (q == 24338951)))) else (if q < 24430642 then (if q < 24430064 then (q == 24365899) else (q == 24430064)) else (if q < 24443188 then (q == 24430642) else (if q < 24448584 then (q == 24443188) else (q == 24448584)))))))) else (if q < 25649236 then (if q < 25010403 then (if q < 24804812 then (if q < 24658561 then (if q < 24539381 then (if q < 24501293 then (q == 24482717) else (q == 24501293)) else (if q < 24636848 then (q == 24539381) else (q == 24636848))) else (if q < 24677262 then (if q < 24677045 then (q == 24658561) else (q == 24677045)) else (if q < 24679947 then (q == 24677262) else (if q < 24776329 then (q == 24679947) else (q == 24776329))))) else (if q < 24919290 then (if q < 24847143 then (if q < 24812349 then (q == 24804812) else (q == 24812349)) else (if q < 24901701 then (q == 24847143) else (q == 24901701))) else (if q < 24943525 then (if q < 24923992 then (q == 24919290) else (q == 24923992)) else (if q < 24994254 then (q == 24943525) else (if q < 25001791 then (q == 24994254) else (q == 25001791)))))) else (if q < 25334328 then (if q < 25112791 then (if q < 25069475 then (if q < 25068897 then (q == 25010403) else (q == 25068897)) else (if q < 25111996 then (q == 25069475) else (q == 25111996))) else (if q < 25177599 then (if q < 25130733 then (q == 25112791) else (q == 25130733)) else (if q < 25264034 then (q == 25177599) else (if q < 25266644 then (q == 25264034) else (q == 25266644))))) else (if q < 25504426 then (if q < 25408063 then (if q < 25343933 then (q == 25334328) else (q == 25343933)) else (if q < 25443030 then (q == 25408063) else (if q < 25463874 then (q == 25443030) else (q == 25463874)))) else (if q < 25559884 then (if q < 25552347 then (q == 25504426) else (q == 25552347)) else (if q < 25613128 then (q == 25559884) else (if q < 25631070 then (q == 25613128) else (q == 25631070))))))) else (if q < 26251961 then (if q < 25994835 then (if q < 25853402 then (if q < 25779462 then (if q < 25692335 then (q == 25649236) else (q == 25692335)) else (if q < 25824737 then (q == 25779462) else (q == 25824737))) else (if q < 25896501 then (if q < 25859531 then (q == 25853402) else (q == 25859531)) else (if q < 25896718 then (q == 25896501) else (if q < 25987298 then (q == 25896718) else (q == 25987298))))) else (if q < 26084765 then (if q < 26014179 then (if q < 26013536 then (q == 25994835) else (q == 26013536)) else (if q < 26081863 then (q == 26014179) else (q == 26081863))) else (if q < 26125179 then (if q < 26106478 then (q == 26084765) else (q == 26106478)) else (if q < 26192568 then (q == 26125179) else (if q < 26211409 then (q == 26192568) else (q == 26211409)))))) else (if q < 26644036 then (if q < 26526997 then (if q < 26454811 then (if q < 26449708 then (q == 26251961) else (q == 26449708)) else (if q < 26516814 then (q == 26454811) else (q == 26516814))) else (if q < 26572272 then (if q < 26535551 then (q == 26526997) else (q == 26535551)) else (if q < 26578650 then (q == 26572272) else (if q < 26625516 then (q == 26578650) else (q == 26625516))))) else (if q < 26761071 then (if q < 26711951 then (if q < 26644253 then (q == 26644036) else (q == 26644253)) else (if q < 26734833 then (q == 26711951) else (if q < 26742370 then (q == 26734833) else (q == 26742370)))) else (if q < 26868692 then (if q < 26791850 then (q == 26761071) else (q == 26791850)) else (if q < 27007223 then (q == 26868692) else (if q < 27007801 then (q == 27007223) else (q == 27007801))))))))) else (if q < 30067277 then (if q < 28619360 then (if q < 27754758 then (if q < 27326185 then (if q < 27204956 then (if q < 27097153 then (if q < 27078987 then (q == 27035888) else (q == 27078987)) else (if q < 27202346 then (q == 27097153) else (q == 27202346))) else (if q < 27264349 then (if q < 27214542 then (q == 27204956) else (q == 27214542)) else (if q < 27301319 then (q == 27264349) else (if q < 27310924 then (q == 27301319) else (q == 27310924))))) else (if q < 27462096 then (if q < 27458587 then (if q < 27375054 then (q == 27326185) else (q == 27375054)) else (if q < 27459486 then (q == 27458587) else (q == 27459486))) else (if q < 27616227 then (if q < 27539385 then (q == 27462096) else (q == 27539385)) else (if q < 27637297 then (q == 27616227) else (if q < 27659326 then (q == 27637297) else (q == 27659326)))))) else (if q < 28190287 then (if q < 27980527 then (if q < 27826522 then (if q < 27791728 then (q == 27754758) else (q == 27791728)) else (if q < 27869017 then (q == 27826522) else (q == 27869017))) else (if q < 28020189 then (if q < 27983468 then (q == 27980527) else (q == 27983468)) else (if q < 28048854 then (q == 28020189) else (if q < 28092170 then (q == 28048854) else (q == 28092170))))) else (if q < 28387442 then (if q < 28208988 then (if q < 28208089 then (q == 28190287) else (q == 28208089)) else (if q < 28226930 then (q == 28208988) else (if q < 28384832 then (q == 28226930) else (q == 28384832)))) else (if q < 28483805 then (if q < 28473877 then (q == 28387442) else (q == 28473877)) else (if q < 28538620 then (q == 28483805) else (if q < 28539263 then (q == 28538620) else (q == 28539263))))))) else (if q < 29286155 then (if q < 28955624 then (if q < 28728062 then (if q < 28650263 then (if q < 28641073 then (q == 28619360) else (q == 28641073)) else (if q < 28662459 then (q == 28650263) else (q == 28662459))) else (if q < 28758841 then (if q < 28731003 then (q == 28728062) else (q == 28731003)) else (if q < 28901802 then (q == 28758841) else (if q < 28906504 then (q == 28901802) else (q == 28906504))))) else (if q < 29064144 then (if q < 28992915 then (if q < 28974214 then (q == 28955624) else (q == 28974214)) else (if q < 29051503 then (q == 28992915) else (q == 29051503))) else (if q < 29202675 then (if q < 29102232 then (q == 29064144) else (q == 29102232)) else (if q < 29221412 then (q == 29202675) else (if q < 29231340 then (q == 29221412) else (q == 29231340)))))) else (if q < 29631748 then (if q < 29409994 then (if q < 29316934 then (if q < 29288765 then (q == 29286155) else (q == 29288765)) else (if q < 29390575 then (q == 29316934) else (q == 29390575))) else (if q < 29534859 then (if q < 29506376 then (q == 29409994) else (q == 29506376)) else (if q < 29542396 then (q == 29534859) else (if q < 29551008 then (q == 29542396) else (q == 29551008))))) else (if q < 29740450 then (if q < 29674847 then (if q < 29654039 then (q == 29631748) else (q == 29654039)) else (if q < 29721106 then (q == 29674847) else (if q < 29721749 then (q == 29721106) else (q == 29721749)))) else (if q < 29970914 then (if q < 29832749 then (q == 29740450) else (q == 29832749)) else (if q < 29987180 then (q == 29970914) else (if q < 30064469 then (q == 29987180) else (q == 30064469)))))))) else (if q < 31586027 then (if q < 30733494 then (if q < 30468641 then (if q < 30175979 then (if q < 30138110 then (if q < 30088990 then (q == 30067277) else (q == 30088990)) else (if q < 30175080 then (q == 30138110) else (q == 30175080))) else (if q < 30298543 then (if q < 30193921 then (q == 30175979) else (q == 30193921)) else (if q < 30403541 then (q == 30298543) else (if q < 30422382 then (q == 30403541) else (q == 30422382))))) else (if q < 30554784 then (if q < 30499420 then (if q < 30471251 then (q == 30468641) else (q == 30471251)) else (if q < 30550149 then (q == 30499420) else (q == 30550149))) else (if q < 30669329 then (if q < 30557686 then (q == 30554784) else (q == 30557686)) else (if q < 30717345 then (q == 30669329) else (if q < 30724882 then (q == 30717345) else (q == 30724882)))))) else (if q < 31184858 then (if q < 30836525 then (if q < 30752014 then (if q < 30734072 then (q == 30733494) else (q == 30734072)) else (if q < 30814812 then (q == 30752014) else (q == 30814812))) else (if q < 30990313 then (if q < 30922615 then (q == 30836525) else (q == 30922615)) else (if q < 31079665 then (q == 30990313) else (if q < 31169666 then (q == 31079665) else (q == 31169666))))) else (if q < 31305221 then (if q < 31188367 then (if q < 31187468 then (q == 31184858) else (q == 31187468)) else (if q < 31246955 then (q == 31188367) else (if q < 31297684 then (q == 31246955) else (q == 31297684)))) else (if q < 31481029 then (if q < 31357566 then (q == 31305221) else (q == 31357566)) else (if q < 31517999 then (q == 31481029) else (if q < 31570074 then (q == 31517999) else (q == 31570074))))))) else (if q < 32367344 then (if q < 31935003 then (if q < 31737848 then (if q < 31641838 then (if q < 31598739 then (q == 31586027) else (q == 31598739)) else (if q < 31737270 then (q == 31641838) else (q == 31737270))) else (if q < 31827200 then (if q < 31746460 then (q == 31737848) else (q == 31746460)) else (if q < 31916558 then (q == 31827200) else (if q < 31934500 then (q == 31916558) else (q == 31934500))))) else (if q < 32172799 then (if q < 32002701 then (if q < 31937905 then (q == 31935003) else (q == 31937905)) else (if q < 32105101 then (q == 32002701) else (if q < 32156832 then (q == 32105101) else (q == 32156832)))) else (if q < 32200148 then (if q < 32199931 then (q == 32172799) else (q == 32199931)) else (if q < 32265534 then (q == 32200148) else (if q < 32317609 then (q == 32265534) else (q == 32317609)))))) else (if q < 32920334 then (if q < 32521775 then (if q < 32370532 then (if q < 32369954 then (q == 32367344) else (q == 32369954)) else (if q < 32389373 then (q == 32370532) else (q == 32389373))) else (if q < 32700485 then (if q < 32632775 then (q == 32521775) else (q == 32632775)) else (if q < 32750236 then (q == 32700485) else (if q < 32753138 then (q == 32750236) else (q == 32753138))))) else (if q < 33046656 then (if q < 32947466 then (if q < 32928946 then (q == 32920334) else (q == 32928946)) else (if q < 32947683 then (q == 32947466) else (if q < 32950293 then (q == 32947683) else (q == 32950293)))) else (if q < 33185187 then (if q < 33117489 then (q == 33046656) else (q == 33117489)) else (if q < 33203924 then (q == 33185187) else (if q < 33268667 then (q == 33203924) else (q == 33268667)))))))))) else (if q < 42724184 then (if q < 37430532 then (if q < 35034102 then (if q < 34018812 then (if q < 33614354 then (if q < 33382920 then (if q < 33380310 then (if q < 33339318 then (q == 33271277) else (q == 33339318)) else (if q < 33382417 then (q == 33380310) else (q == 33382417))) else (if q < 33537065 then (if q < 33448020 then (q == 33382920) else (q == 33448020)) else (if q < 33553018 then (q == 33537065) else (if q < 33604749 then (q == 33553018) else (q == 33604749))))) else (if q < 33794191 then (if q < 33713451 then (if q < 33704261 then (q == 33614354) else (q == 33704261)) else (if q < 33765526 then (q == 33713451) else (q == 33765526))) else (if q < 33932722 then (if q < 33815261 then (q == 33794191) else (q == 33815261)) else (if q < 33953426 then (q == 33932722) else (if q < 33969692 then (q == 33953426) else (q == 33969692)))))) else (if q < 34453763 then (if q < 34283957 then (if q < 34129952 then (if q < 34046981 then (q == 34018812) else (q == 34046981)) else (if q < 34281055 then (q == 34129952) else (q == 34281055))) else (if q < 34352284 then (if q < 34284600 then (q == 34283957) else (q == 34284600)) else (if q < 34395600 then (q == 34352284) else (if q < 34451153 then (q == 34395600) else (q == 34451153))))) else (if q < 34716584 then (if q < 34565406 then (if q < 34562796 then (q == 34453763) else (q == 34562796)) else (if q < 34651841 then (q == 34565406) else (if q < 34700961 then (q == 34651841) else (q == 34700961)))) else (if q < 34787235 then (if q < 34717227 then (q == 34716584) else (q == 34717227)) else (if q < 34895937 then (q == 34787235) else (if q < 35031492 then (q == 34895937) else (q == 35031492))))))) else (if q < 35920417 then (if q < 35463541 then (if q < 35229467 then (if q < 35152178 then (if q < 35062271 then (q == 35034102) else (q == 35062271)) else (if q < 35201298 then (q == 35152178) else (q == 35201298))) else (if q < 35287733 then (if q < 35280196 then (q == 35229467) else (q == 35280196)) else (if q < 35296345 then (q == 35287733) else (if q < 35399376 then (q == 35296345) else (q == 35399376))))) else (if q < 35728972 then (if q < 35466729 then (if q < 35464119 then (q == 35463541) else (q == 35464119)) else (if q < 35534770 then (q == 35466729) else (q == 35534770))) else (if q < 35809806 then (if q < 35732517 then (q == 35728972) else (q == 35732517)) else (if q < 35899070 then (q == 35809806) else (if q < 35899713 then (q == 35899070) else (q == 35899713)))))) else (if q < 36646605 then (if q < 36300121 then (if q < 36148878 then (if q < 36043880 then (q == 35920417) else (q == 36043880)) else (if q < 36248046 then (q == 36148878) else (q == 36248046))) else (if q < 36478510 then (if q < 36476507 then (q == 36300121) else (q == 36476507)) else (if q < 36479409 then (q == 36478510) else (if q < 36497351 then (q == 36479409) else (q == 36497351))))) else (if q < 36929978 then (if q < 36667952 then (if q < 36649215 then (q == 36646605) else (q == 36649215)) else (if q < 36735650 then (q == 36667952) else (if q < 36911458 then (q == 36735650) else (q == 36911458)))) else (if q < 36932805 then (if q < 36930195 then (q == 36929978) else (q == 36930195)) else (if q < 37226045 then (q == 36932805) else (if q < 37263336 then (q == 37226045) else (q == 37263336)))))))) else (if q < 39686350 then (if q < 38408531 then (if q < 37902169 then (if q < 37658993 then (if q < 37490898 then (if q < 37483185 then (q == 37430532) else (q == 37483185)) else (if q < 37491797 then (q == 37490898) else (q == 37491797))) else (if q < 37680340 then (if q < 37660996 then (q == 37658993) else (q == 37660996)) else (if q < 37695963 then (q == 37680340) else (if q < 37748038 then (q == 37695963) else (q == 37748038))))) else (if q < 38115869 then (if q < 38010871 then (if q < 37945268 then (q == 37902169) else (q == 37945268)) else (if q < 38112464 then (q == 38010871) else (q == 38112464))) else (if q < 38267112 then (if q < 38238433 then (q == 38115869) else (q == 38238433)) else (if q < 38334796 then (q == 38267112) else (if q < 38378112 then (q == 38334796) else (q == 38378112)))))) else (if q < 39016614 then (if q < 38673962 then (if q < 38495573 then (if q < 38443498 then (q == 38408531) else (q == 38443498)) else (if q < 38673384 then (q == 38495573) else (q == 38673384))) else (if q < 38825205 then (if q < 38692803 then (q == 38673962) else (q == 38692803)) else (if q < 38878449 then (q == 38825205) else (if q < 39014004 then (q == 38878449) else (q == 39014004))))) else (if q < 39457889 then (if q < 39128257 then (if q < 39125647 then (q == 39016614) else (q == 39125647)) else (if q < 39350086 then (q == 39128257) else (if q < 39420919 then (q == 39350086) else (q == 39420919)))) else (if q < 39517282 then (if q < 39458788 then (q == 39457889) else (q == 39458788)) else (if q < 39574707 then (q == 39517282) else (if q < 39625984 then (q == 39574707) else (q == 39625984))))))) else (if q < 41212066 then (if q < 40273122 then (if q < 39856448 then (if q < 39764149 then (if q < 39715029 then (q == 39686350) else (q == 39715029)) else (if q < 39792318 then (q == 39764149) else (q == 39792318))) else (if q < 40026392 then (if q < 40007691 then (q == 39856448) else (q == 40007691)) else (if q < 40097621 then (q == 40026392) else (if q < 40205424 then (q == 40097621) else (q == 40205424))))) else (if q < 40757193 then (if q < 40461921 then (if q < 40322242 then (q == 40273122) else (q == 40322242)) else (if q < 40462564 then (q == 40461921) else (if q < 40640375 then (q == 40462564) else (q == 40640375)))) else (if q < 41020657 then (if q < 40868836 then (q == 40757193) else (q == 40868836)) else (if q < 41208557 then (q == 41020657) else (if q < 41209456 then (q == 41208557) else (q == 41209456)))))) else (if q < 42203143 then (if q < 41504728 then (if q < 41455608 then (if q < 41387910 then (q == 41212066) else (q == 41387910)) else (if q < 41474309 then (q == 41455608) else (q == 41474309))) else (if q < 41653341 then (if q < 41541698 then (q == 41504728) else (q == 41541698)) else (if q < 41770159 then (q == 41653341) else (if q < 41993383 then (q == 41770159) else (q == 41993383))))) else (if q < 42391043 then (if q < 42221844 then (if q < 42220945 then (q == 42203143) else (q == 42220945)) else (if q < 42223847 then (q == 42221844) else (if q < 42289233 then (q == 42223847) else (q == 42289233)))) else (if q < 42554086 then (if q < 42551476 then (q == 42391043) else (q == 42551476)) else (if q < 42656474 then (q == 42554086) else (if q < 42675315 then (q == 42656474) else (q == 42675315))))))))) else (if q < 49479585 then (if q < 45598883 then (if q < 44187936 then (if q < 43471719 then (if q < 43236235 then (if q < 42952645 then (if q < 42835827 then (q == 42724184) else (q == 42835827)) else (if q < 42971382 then (q == 42952645) else (q == 42971382))) else (if q < 43403431 then (if q < 43301621 then (q == 43236235) else (q == 43301621)) else (if q < 43404009 then (q == 43403431) else (if q < 43441300 then (q == 43404009) else (q == 43441300))))) else (if q < 43737150 then (if q < 43733962 then (if q < 43668862 then (q == 43471719) else (q == 43668862)) else (if q < 43736572 then (q == 43733962) else (q == 43736572))) else (if q < 43983770 then (if q < 43838960 then (q == 43737150) else (q == 43838960)) else (if q < 43999393 then (q == 43983770) else (if q < 44080133 then (q == 43999393) else (q == 44080133)))))) else (if q < 44749538 then (if q < 44419299 then (if q < 44304754 then (if q < 44188835 then (q == 44187936) else (q == 44188835)) else (if q < 44416397 then (q == 44304754) else (q == 44416397))) else (if q < 44570542 then (if q < 44484107 then (q == 44419299) else (q == 44484107)) else (if q < 44586495 then (q == 44570542) else (if q < 44746928 then (q == 44586495) else (q == 44746928))))) else (if q < 45203226 then (if q < 44919636 then (if q < 44851348 then (q == 44749538) else (q == 44851348)) else (if q < 45003169 then (q == 44919636) else (if q < 45181879 then (q == 45003169) else (q == 45181879)))) else (if q < 45370422 then (if q < 45320044 then (q == 45203226) else (q == 45320044)) else (if q < 45431687 then (q == 45370422) else (if q < 45487240 then (q == 45431687) else (q == 45487240))))))) else (if q < 47398678 then (if q < 46271745 then (if q < 45932024 then (if q < 45752671 then (if q < 45635853 then (q == 45598883) else (q == 45635853)) else (if q < 45929414 then (q == 45752671) else (q == 45929414))) else (if q < 46018459 then (if q < 45950761 then (q == 45932024) else (q == 45950761)) else (if q < 46067579 then (q == 46018459) else (if q < 46185655 then (q == 46067579) else (q == 46185655))))) else (if q < 46818339 then (if q < 46500206 then (if q < 46383388 then (q == 46271745) else (q == 46383388)) else (if q < 46765994 then (q == 46500206) else (q == 46765994))) else (if q < 46953894 then (if q < 46935157 then (q == 46818339) else (q == 46935157)) else (if q < 47284133 then (q == 46953894) else (if q < 47287035 then (q == 47284133) else (q == 47287035)))))) else (if q < 48299423 then (if q < 47682692 then (if q < 47515496 then (if q < 47454231 then (q == 47398678) else (q == 47454231)) else (if q < 47565874 then (q == 47515496) else (q == 47565874))) else (if q < 47966282 then (if q < 47719662 then (q == 47682692) else (q == 47719662)) else (if q < 48034570 then (q == 47966282) else (if q < 48296813 then (q == 48034570) else (q == 48296813))))) else (if q < 48732050 then (if q < 48466619 then (if q < 48401811 then (q == 48299423) else (q == 48401811)) else (if q < 48467197 then (q == 48466619) else (if q < 48729440 then (q == 48467197) else (q == 48729440)))) else (if q < 49046958 then (if q < 48902148 then (q == 48732050) else (q == 48902148)) else (if q < 49149346 then (q == 49046958) else (if q < 49414199 then (q == 49149346) else (q == 49414199)))))))) else (if q < 55224922 then (if q < 52017082 then (if q < 50491366 then (if q < 49911926 then (if q < 49649683 then (if q < 49482487 then (q == 49479585) else (q == 49482487)) else (if q < 49744730 then (q == 49649683) else (q == 49744730))) else (if q < 49933273 then (if q < 49914536 then (q == 49911926) else (q == 49914536)) else (if q < 50050091 then (q == 49933273) else (if q < 50161734 then (q == 50050091) else (q == 50161734))))) else (if q < 50748506 then (if q < 50494875 then (if q < 50492265 then (q == 50491366) else (q == 50492265)) else (if q < 50662071 then (q == 50494875) else (q == 50662071))) else (if q < 51498008 then (if q < 51381190 then (q == 50748506) else (q == 51381190)) else (if q < 51673852 then (q == 51498008) else (if q < 51939283 then (q == 51673852) else (q == 51939283)))))) else (if q < 53757661 then (if q < 52686818 then (if q < 52245543 then (if q < 52128725 then (q == 52017082) else (q == 52128725)) else (if q < 52575175 then (q == 52245543) else (q == 52575175))) else (if q < 53121769 then (if q < 53029470 then (q == 52686818) else (q == 53029470)) else (if q < 53464999 then (q == 53121769) else (if q < 53587563 then (q == 53464999) else (q == 53587563))))) else (if q < 54477387 then (if q < 54023092 then (if q < 53869304 then (q == 53757661) else (q == 53869304)) else (if q < 54212534 then (q == 54023092) else (if q < 54474777 then (q == 54212534) else (q == 54474777)))) else (if q < 54770627 then (if q < 54770049 then (q == 54477387) else (q == 54770049)) else (if q < 55035480 then (q == 54770627) else (if q < 55205578 then (q == 55035480) else (q == 55205578))))))) else (if q < 59765527 then (if q < 57002471 then (if q < 56217966 then (if q < 55783015 then (if q < 55554554 then (q == 55224922) else (q == 55554554)) else (if q < 55953113 then (q == 55783015) else (q == 55953113))) else (if q < 56669330 then (if q < 56236703 then (q == 56217966) else (q == 56236703)) else (if q < 56737040 then (q == 56669330) else (if q < 56965501 then (q == 56737040) else (q == 56965501))))) else (if q < 58320512 then (if q < 57750006 then (if q < 57684620 then (q == 57002471) else (q == 57684620)) else (if q < 57851816 then (q == 57750006) else (if q < 58184957 then (q == 57851816) else (q == 58184957)))) else (if q < 58753139 then (if q < 58432155 then (q == 58320512) else (q == 58432155)) else (if q < 58932492 then (q == 58753139) else (if q < 59332900 then (q == 58932492) else (q == 59332900)))))) else (if q < 62414667 then (if q < 60780817 then (if q < 59935625 then (if q < 59768429 then (q == 59765527) else (q == 59768429)) else (if q < 60515964 then (q == 59935625) else (q == 60515964))) else (if q < 61299891 then (if q < 60948013 then (q == 60780817) else (q == 60948013)) else (if q < 61528352 then (q == 61299891) else (if q < 61732518 then (q == 61528352) else (q == 61732518))))) else (if q < 65510864 then (if q < 62915004 then (if q < 62747808 then (q == 62414667) else (q == 62747808)) else (if q < 63495343 then (q == 62915004) else (if q < 64498476 then (q == 63495343) else (q == 64498476)))) else (if q < 68035948 then (if q < 67477855 then (q == 65510864) else (q == 67477855)) else (if q < 69218434 then (q == 68035948) else (if q < 73781285 then (q == 69218434) else (q == 73781285)))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 255189549 22424436 hit4) (upCost.drop 0) 4 69407498 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan (hit4) (downCost.drop 13) 2 73781285 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan (hit4) (downCost.drop 13) 1 54249332 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan (hit4) (downCost.drop 12) 2 73781285 0 = false := by
  change scan (hit4) (19531953 :: downCost.drop 13) 2 73781285 0 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 13) 2 73781285 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan (hit4) (downCost.drop 12) 1 54548851 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan (hit4) (downCost.drop 11) 2 73781285 0 = false := by
  change scan (hit4) (19232434 :: downCost.drop 12) 2 73781285 0 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 12) 2 73781285 0
    (by decide) (by decide) down4Chunk2 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan (hit4) (downCost.drop 11) 1 55040304 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan (hit4) (downCost.drop 10) 2 73781285 0 = false := by
  change scan (hit4) (18740981 :: downCost.drop 11) 2 73781285 0 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 11) 2 73781285 0
    (by decide) (by decide) down4Chunk4 down4Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan (hit4) (downCost.drop 10) 1 55585640 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan (hit4) (downCost.drop 9) 2 73781285 0 = false := by
  change scan (hit4) (18195645 :: downCost.drop 10) 2 73781285 0 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 10) 2 73781285 0
    (by decide) (by decide) down4Chunk6 down4Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan (hit4) (downCost.drop 9) 1 55780046 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan (hit4) (downCost.drop 8) 2 73781285 0 = false := by
  change scan (hit4) (18001239 :: downCost.drop 9) 2 73781285 0 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 9) 2 73781285 0
    (by decide) (by decide) down4Chunk8 down4Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan (hit4) (downCost.drop 8) 1 56853297 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan (hit4) (downCost.drop 7) 2 73781285 0 = false := by
  change scan (hit4) (16927988 :: downCost.drop 8) 2 73781285 0 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 8) 2 73781285 0
    (by decide) (by decide) down4Chunk10 down4Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan (hit4) (downCost.drop 7) 1 57089233 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan (hit4) (downCost.drop 6) 2 73781285 0 = false := by
  change scan (hit4) (16692052 :: downCost.drop 7) 2 73781285 0 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 7) 2 73781285 0
    (by decide) (by decide) down4Chunk12 down4Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan (hit4) (downCost.drop 6) 1 57583610 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan (hit4) (downCost.drop 5) 2 73781285 0 = false := by
  change scan (hit4) (16197675 :: downCost.drop 6) 2 73781285 0 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 6) 2 73781285 0
    (by decide) (by decide) down4Chunk14 down4Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan (hit4) (downCost.drop 5) 1 57842363 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan (hit4) (downCost.drop 4) 2 73781285 0 = false := by
  change scan (hit4) (15938922 :: downCost.drop 5) 2 73781285 0 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 5) 2 73781285 0
    (by decide) (by decide) down4Chunk16 down4Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan (hit4) (downCost.drop 4) 1 59566864 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan (hit4) (downCost.drop 3) 2 73781285 0 = false := by
  change scan (hit4) (14214421 :: downCost.drop 4) 2 73781285 0 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 4) 2 73781285 0
    (by decide) (by decide) down4Chunk18 down4Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan (hit4) (downCost.drop 3) 1 61612089 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan (hit4) (downCost.drop 2) 2 73781285 0 = false := by
  change scan (hit4) (12169196 :: downCost.drop 3) 2 73781285 0 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 3) 2 73781285 0
    (by decide) (by decide) down4Chunk20 down4Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan (hit4) (downCost.drop 2) 1 62371524 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan (hit4) (downCost.drop 1) 2 73781285 0 = false := by
  change scan (hit4) (11409761 :: downCost.drop 2) 2 73781285 0 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 2) 2 73781285 0
    (by decide) (by decide) down4Chunk22 down4Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan (hit4) (downCost.drop 1) 1 62766610 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan (hit4) (downCost.drop 0) 2 73781285 0 = false := by
  change scan (hit4) (11014675 :: downCost.drop 1) 2 73781285 0 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 1) 2 73781285 0
    (by decide) (by decide) down4Chunk24 down4Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 255189549 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 255189549 91831934 2 4 22424436 18050649 downCost upCost queries hit4 downOrder upOrder qBound
  · exact floor ([11014675,11409761] : List ℕ).toFinset downCost.toFinset 2 11409761 22424436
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1.H3 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1.H3 := SparseExchangePoints.answer
