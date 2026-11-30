import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1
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



private def downCost : List ℕ := [10192854,11014675,11409761,12169196,14214421,15938922,16197675,16692052,16927988,18001239,18195645,18740981,19232434,19531953,19941697,20307062,20419567,20917831,21005438,21246169,21389316,21793888,21885093,21927087,22004290,22039667,22104380,22211826,22275509,22310960,22354926,22367370,22389289,22415561,22422763,22440375,22452920,22459007,22461478,22465443,22469404,22470305,22472086,22472709,22472904,22473133,22473191,22473242]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 252235976+94785507 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 29889159 then (if q < 24891357 then (if q < 22945210 then (if q < 21932822 then (if q < 21597427 then (if q < 21362316 then (if q < 21296930 then (if q < 21245277 then (q == 21235094) else (if q < 21253831 then (q == 21245277) else (q == 21253831))) else (if q < 21335184 then (q == 21296930) else (if q < 21343796 then (q == 21335184) else (q == 21343796)))) else (if q < 21464126 then (if q < 21362533 then (q == 21362316) else (if q < 21430231 then (q == 21362533) else (q == 21430231))) else (if q < 21479351 then (q == 21464126) else (if q < 21510130 then (q == 21479351) else (q == 21510130))))) else (if q < 21728055 then (if q < 21677326 then (if q < 21600037 then (q == 21597427) else (if q < 21618774 then (q == 21600037) else (q == 21618774))) else (if q < 21683517 then (q == 21677326) else (if q < 21686458 then (q == 21683517) else (q == 21686458)))) else (if q < 21795160 then (if q < 21735592 then (q == 21728055) else (if q < 21754168 then (q == 21735592) else (q == 21754168))) else (if q < 21847235 then (if q < 21797267 then (q == 21795160) else (q == 21797267)) else (if q < 21911978 then (q == 21847235) else (q == 21911978)))))) else (if q < 22365666 then (if q < 22177766 then (if q < 22029204 then (if q < 21982629 then (q == 21932822) else (if q < 22019599 then (q == 21982629) else (q == 22019599))) else (if q < 22044465 then (q == 22029204) else (if q < 22176867 then (q == 22044465) else (q == 22176867)))) else (if q < 22257665 then (if q < 22180376 then (q == 22177766) else (if q < 22230111 then (q == 22180376) else (q == 22230111))) else (if q < 22347572 then (if q < 22346929 then (q == 22257665) else (q == 22346929)) else (if q < 22365449 then (q == 22347572) else (q == 22365449))))) else (if q < 22701748 then (if q < 22544802 then (if q < 22368276 then (q == 22365666) else (if q < 22461831 then (q == 22368276) else (q == 22461831))) else (if q < 22695905 then (q == 22544802) else (if q < 22698807 then (q == 22695905) else (q == 22698807)))) else (if q < 22866003 then (if q < 22767134 then (q == 22701748) else (if q < 22810450 then (q == 22767134) else (q == 22810450))) else (if q < 22926369 then (if q < 22868944 then (q == 22866003) else (q == 22868944)) else (if q < 22927268 then (q == 22926369) else (q == 22927268))))))) else (if q < 23813583 then (if q < 23380739 then (if q < 23143980 then (if q < 23094464 then (if q < 22977646 then (q == 22945210) else (if q < 23066691 then (q == 22977646) else (q == 23066691))) else (if q < 23115811 then (q == 23094464) else (if q < 23131434 then (q == 23115811) else (q == 23131434)))) else (if q < 23337640 then (if q < 23183509 then (q == 23143980) else (if q < 23202085 then (q == 23183509) else (q == 23202085))) else (if q < 23377837 then (if q < 23359353 then (q == 23337640) else (q == 23359353)) else (if q < 23378054 then (q == 23377837) else (q == 23378054))))) else (if q < 23624784 then (if q < 23477121 then (if q < 23446342 then (q == 23380739) else (if q < 23449283 then (q == 23446342) else (q == 23449283))) else (if q < 23547935 then (q == 23477121) else (if q < 23620082 then (q == 23547935) else (q == 23620082)))) else (if q < 23695046 then (if q < 23644317 then (q == 23624784) else (if q < 23673904 then (q == 23644317) else (q == 23673904))) else (if q < 23711195 then (if q < 23702583 then (q == 23695046) else (q == 23702583)) else (if q < 23770267 then (q == 23711195) else (q == 23770267)))))) else (if q < 24350028 then (if q < 24108855 then (if q < 23878969 then (if q < 23814226 then (q == 23813583) else (if q < 23878391 then (q == 23814226) else (q == 23878391))) else (if q < 23931044 then (q == 23878969) else (if q < 23949620 then (q == 23931044) else (q == 23949620)))) else (if q < 24224656 then (if q < 24128274 then (q == 24108855) else (if q < 24143822 then (q == 24128274) else (q == 24143822))) else (if q < 24260676 then (if q < 24253139 then (q == 24224656) else (q == 24253139)) else (if q < 24313920 then (q == 24260676) else (q == 24313920))))) else (if q < 24563728 then (if q < 24458730 then (if q < 24372319 then (q == 24350028) else (if q < 24393127 then (q == 24372319) else (q == 24393127))) else (if q < 24560323 then (q == 24458730) else (if q < 24561118 then (q == 24560323) else (q == 24561118)))) else (if q < 24785557 then (if q < 24714971 then (q == 24563728) else (if q < 24782655 then (q == 24714971) else (q == 24782655))) else (if q < 24825971 then (if q < 24807270 then (q == 24785557) else (q == 24807270)) else (if q < 24856390 then (q == 24825971) else (q == 24856390)))))))) else (if q < 27088812 then (if q < 25905748 then (if q < 25344828 then (if q < 25121821 then (if q < 24912201 then (if q < 24893360 then (q == 24891357) else (if q < 24894259 then (q == 24893360) else (q == 24894259))) else (if q < 24952753 then (q == 24912201) else (if q < 25061455 then (q == 24952753) else (q == 25061455)))) else (if q < 25227789 then (if q < 25140662 then (q == 25121821) else (if q < 25150500 then (q == 25140662) else (q == 25150500))) else (if q < 25273064 then (q == 25227789) else (if q < 25326308 then (q == 25273064) else (q == 25326308))))) else (if q < 25554805 then (if q < 25443162 then (if q < 25345045 then (q == 25344828) else (if q < 25435625 then (q == 25345045) else (q == 25435625))) else (if q < 25461863 then (q == 25443162) else (if q < 25533092 then (q == 25461863) else (q == 25533092)))) else (if q < 25708593 then (if q < 25573506 then (q == 25554805) else (if q < 25640895 then (q == 25573506) else (q == 25640895))) else (if q < 25898035 then (if q < 25797945 then (q == 25708593) else (q == 25797945)) else (if q < 25903138 then (q == 25898035) else (q == 25903138)))))) else (if q < 26456128 then (if q < 26160278 then (if q < 26026977 then (if q < 25906647 then (q == 25905748) else (if q < 25965141 then (q == 25906647) else (q == 25965141))) else (if q < 26073843 then (q == 26026977) else (if q < 26075846 then (q == 26073843) else (q == 26075846)))) else (if q < 26304307 then (if q < 26162888 then (q == 26160278) else (if q < 26240177 then (q == 26162888) else (q == 26240177))) else (if q < 26360118 then (if q < 26317019 then (q == 26304307) else (q == 26317019)) else (if q < 26455550 then (q == 26360118) else (q == 26455550))))) else (if q < 26792962 then (if q < 26653283 then (if q < 26527314 then (q == 26456128) else (if q < 26545480 then (q == 26527314) else (q == 26545480))) else (if q < 26720981 then (q == 26653283) else (if q < 26749646 then (q == 26720981) else (q == 26749646)))) else (if q < 26909780 then (if q < 26823381 then (q == 26792962) else (if q < 26891079 then (q == 26823381) else (q == 26891079))) else (if q < 27085624 then (if q < 26910423 then (q == 26909780) else (q == 26910423)) else (if q < 27088234 then (q == 27085624) else (q == 27088234))))))) else (if q < 28512471 then (if q < 27903467 then (if q < 27468516 then (if q < 27351055 then (if q < 27107653 then (q == 27088812) else (if q < 27240055 then (q == 27107653) else (q == 27240055))) else (if q < 27428854 then (q == 27351055) else (if q < 27431795 then (q == 27428854) else (q == 27431795)))) else (if q < 27656416 then (if q < 27540497 then (q == 27468516) else (if q < 27638614 then (q == 27540497) else (q == 27638614))) else (if q < 27764936 then (if q < 27657315 then (q == 27656416) else (q == 27657315)) else (if q < 27835769 then (q == 27764936) else (q == 27835769))))) else (if q < 28101200 then (if q < 27986947 then (if q < 27922204 then (q == 27903467) else (if q < 27932132 then (q == 27922204) else (q == 27932132))) else (if q < 27989557 then (q == 27986947) else (if q < 28098590 then (q == 27989557) else (q == 28098590)))) else (if q < 28271298 then (if q < 28110786 then (q == 28101200) else (if q < 28207168 then (q == 28110786) else (q == 28207168))) else (if q < 28422541 then (if q < 28354831 then (q == 28271298) else (q == 28354831)) else (if q < 28441242 then (q == 28422541) else (q == 28441242)))))) else (if q < 29172043 then (if q < 28765261 then (if q < 28671706 then (if q < 28533541 then (q == 28512471) else (if q < 28651002 then (q == 28533541) else (q == 28651002))) else (if q < 28687972 then (q == 28671706) else (if q < 28737092 then (q == 28687972) else (q == 28737092)))) else (if q < 28999335 then (if q < 28838902 then (q == 28765261) else (if q < 28876771 then (q == 28838902) else (q == 28876771))) else (if q < 29123174 then (if q < 29104333 then (q == 28999335) else (q == 29104333)) else (if q < 29169433 then (q == 29123174) else (q == 29169433))))) else (if q < 29435507 then (if q < 29370121 then (if q < 29281076 then (q == 29172043) else (if q < 29283686 then (q == 29281076) else (q == 29283686))) else (if q < 29419241 then (q == 29370121) else (if q < 29434864 then (q == 29419241) else (q == 29434864)))) else (if q < 29623407 then (if q < 29515604 then (q == 29435507) else (if q < 29537317 then (q == 29515604) else (q == 29537317))) else (if q < 29851868 then (if q < 29624306 then (q == 29623407) else (q == 29624306)) else (if q < 29870458 then (q == 29851868) else (q == 29870458))))))))) else (if q < 37196365 then (if q < 32831247 then (if q < 31194787 then (if q < 30527992 then (if q < 30181821 then (if q < 29998476 then (if q < 29919578 then (q == 29889159) else (if q < 29947747 then (q == 29919578) else (q == 29947747))) else (if q < 30006013 then (q == 29998476) else (if q < 30117656 then (q == 30006013) else (q == 30117656)))) else (if q < 30286819 then (if q < 30182399 then (q == 30181821) else (if q < 30185009 then (q == 30182399) else (q == 30185009))) else (if q < 30438640 then (q == 30286819) else (if q < 30447252 then (q == 30438640) else (q == 30447252))))) else (if q < 30805893 then (if q < 30635795 then (if q < 30617350 then (q == 30527992) else (if q < 30617993 then (q == 30617350) else (q == 30617993))) else (if q < 30636694 then (q == 30635795) else (if q < 30638697 then (q == 30636694) else (q == 30638697)))) else (if q < 31018401 then (if q < 30867158 then (q == 30805893) else (if q < 30966326 then (q == 30867158) else (q == 30966326))) else (if q < 31071324 then (if q < 31034354 then (q == 31018401) else (q == 31034354)) else (if q < 31090165 then (q == 31071324) else (q == 31090165)))))) else (if q < 32081102 then (if q < 31621126 then (if q < 31386232 then (if q < 31364885 then (q == 31194787) else (if q < 31367495 then (q == 31364885) else (q == 31367495))) else (if q < 31451028 then (q == 31386232) else (if q < 31453930 then (q == 31451028) else (q == 31453930)))) else (if q < 31648475 then (if q < 31629738 then (q == 31621126) else (if q < 31648258 then (q == 31629738) else (q == 31648258))) else (if q < 31818281 then (if q < 31651085 then (q == 31648475) else (q == 31651085)) else (if q < 31818859 then (q == 31818281) else (q == 31818859))))) else (if q < 32398620 then (if q < 32201465 then (if q < 32083712 then (q == 32081102) else (if q < 32148812 then (q == 32083712) else (q == 32148812))) else (if q < 32253810 then (q == 32201465) else (if q < 32377273 then (q == 32253810) else (q == 32377273)))) else (if q < 32494983 then (if q < 32414243 then (q == 32398620) else (if q < 32466318 then (q == 32414243) else (q == 32466318))) else (if q < 32719604 then (if q < 32633514 then (q == 32494983) else (q == 32633514)) else (if q < 32830744 then (q == 32719604) else (q == 32830744))))))) else (if q < 34510598 then (if q < 33732284 then (if q < 33161778 then (if q < 33001345 then (if q < 32834149 then (q == 32831247) else (if q < 32985392 then (q == 32834149) else (q == 32985392))) else (if q < 33053076 then (q == 33001345) else (if q < 33096392 then (q == 33053076) else (q == 33096392)))) else (if q < 33266198 then (if q < 33213853 then (q == 33161778) else (if q < 33263588 then (q == 33213853) else (q == 33263588))) else (if q < 33418019 then (if q < 33401753 then (q == 33266198) else (q == 33401753)) else (if q < 33596729 then (q == 33418019) else (q == 33596729))))) else (if q < 34100168 then (if q < 33846537 then (if q < 33734894 then (q == 33732284) else (if q < 33843927 then (q == 33734894) else (q == 33843927))) else (if q < 33902090 then (q == 33846537) else (if q < 34013733 then (q == 33902090) else (q == 34013733)))) else (if q < 34235562 then (if q < 34164911 then (q == 34100168) else (if q < 34167521 then (q == 34164911) else (q == 34167521))) else (if q < 34433309 then (if q < 34344264 then (q == 34235562) else (q == 34344264)) else (if q < 34482429 then (q == 34433309) else (q == 34482429)))))) else (if q < 35927736 then (if q < 35180201 then (if q < 34849670 then (if q < 34600505 then (q == 34510598) else (if q < 34744672 then (q == 34600505) else (q == 34744672))) else (if q < 34915056 then (q == 34849670) else (if q < 35177299 then (q == 34915056) else (q == 35177299)))) else (if q < 35350007 then (if q < 35180844 then (q == 35180201) else (if q < 35347397 then (q == 35180844) else (q == 35347397))) else (if q < 35597205 then (if q < 35368744 then (q == 35350007) else (q == 35368744)) else (if q < 35926837 then (q == 35597205) else (q == 35926837))))) else (if q < 36381132 then (if q < 36183977 then (if q < 35930346 then (q == 35927736) else (if q < 36097542 then (q == 35930346) else (q == 36097542))) else (if q < 36192589 then (q == 36183977) else (if q < 36359785 then (q == 36192589) else (q == 36359785)))) else (if q < 36939225 then (if q < 36711663 then (q == 36381132) else (if q < 36816661 then (q == 36711663) else (q == 36816661))) else (if q < 37109323 then (if q < 36940124 then (q == 36939225) else (q == 36940124)) else (if q < 37144290 then (q == 37109323) else (q == 37144290)))))))) else (if q < 43447720 then (if q < 40205520 then (if q < 38576584 then (if q < 38121711 then (if q < 37564196 then (if q < 37374754 then (q == 37196365) else (if q < 37393595 then (q == 37374754) else (q == 37393595))) else (if q < 37826439 then (q == 37564196) else (if q < 37829049 then (q == 37826439) else (q == 37829049)))) else (if q < 38326776 then (if q < 38122289 then (q == 38121711) else (if q < 38159580 then (q == 38122289) else (q == 38159580))) else (if q < 38464941 then (if q < 38387142 then (q == 38326776) else (q == 38387142)) else (if q < 38557240 then (q == 38464941) else (q == 38557240))))) else (if q < 39163356 then (if q < 38907115 then (if q < 38798413 then (q == 38576584) else (if q < 38906216 then (q == 38798413) else (q == 38906216))) else (if q < 39023034 then (q == 38907115) else (if q < 39134677 then (q == 39023034) else (q == 39134677)))) else (if q < 39721449 then (if q < 39304775 then (q == 39163356) else (if q < 39569628 then (q == 39304775) else (q == 39569628))) else (if q < 39912858 then (if q < 39910248 then (q == 39721449) else (q == 39910248)) else (if q < 40088702 then (q == 39912858) else (q == 40088702)))))) else (if q < 42002413 then (if q < 40922636 then (if q < 40470951 then (if q < 40317163 then (q == 40205520) else (if q < 40354133 then (q == 40317163) else (q == 40354133))) else (if q < 40660393 then (q == 40470951) else (if q < 40903935 then (q == 40660393) else (q == 40903935)))) else (if q < 41218486 then (if q < 40990025 then (q == 40922636) else (if q < 41101668 then (q == 40990025) else (q == 41101668))) else (if q < 41653437 then (if q < 41536619 then (q == 41218486) else (q == 41536619)) else (if q < 41672174 then (q == 41653437) else (q == 41672174))))) else (if q < 42684562 then (if q < 42284154 then (if q < 42104801 then (q == 42002413) else (if q < 42172511 then (q == 42104801) else (q == 42172511))) else (if q < 42400972 then (q == 42284154) else (if q < 42437942 then (q == 42400972) else (q == 42437942)))) else (if q < 43120091 then (if q < 42889627 then (q == 42684562) else (if q < 43117189 then (q == 42889627) else (q == 43117189))) else (if q < 43185477 then (if q < 43184899 then (q == 43120091) else (q == 43184899)) else (if q < 43287287 then (q == 43185477) else (q == 43287287))))))) else (if q < 47850138 then (if q < 45084180 then (if q < 44299675 then (if q < 43867626 then (if q < 43450330 then (q == 43447720) else (if q < 43620428 then (q == 43450330) else (q == 43620428))) else (if q < 44132479 then (q == 43867626) else (if q < 44197865 then (q == 44132479) else (q == 44197865)))) else (if q < 44632816 then (if q < 44367963 then (q == 44299675) else (if q < 44630206 then (q == 44367963) else (q == 44630206))) else (if q < 44768371 then (if q < 44651553 then (q == 44632816) else (q == 44651553)) else (if q < 44880014 then (q == 44768371) else (q == 44880014))))) else (if q < 46266666 then (if q < 45466786 then (if q < 45200998 then (q == 45084180) else (if q < 45380351 then (q == 45200998) else (q == 45380351))) else (if q < 46099470 then (q == 45466786) else (if q < 46216288 then (q == 46099470) else (q == 46216288)))) else (if q < 46847005 then (if q < 46383484 then (q == 46266666) else (if q < 46735362 then (q == 46383484) else (q == 46735362))) else (if q < 47167989 then (if q < 46963823 then (q == 46847005) else (q == 46963823)) else (if q < 47747750 then (q == 47167989) else (q == 47747750)))))) else (if q < 52570096 then (if q < 49193057 then (if q < 48350475 then (if q < 48180377 then (q == 47850138) else (if q < 48183279 then (q == 48180377) else (q == 48183279))) else (if q < 48862526 then (q == 48350475) else (if q < 48930814 then (q == 48862526) else (q == 48930814)))) else (if q < 49943202 then (if q < 49195667 then (q == 49193057) else (if q < 49362863 then (q == 49195667) else (q == 49362863))) else (if q < 50946335 then (if q < 50829517 then (q == 49943202) else (q == 50829517)) else (if q < 51387610 then (q == 50946335) else (q == 51387610))))) else (if q < 55666293 then (if q < 53925714 then (if q < 52913326 then (q == 52570096) else (if q < 53471419 then (q == 52913326) else (q == 53471419))) else (if q < 54483807 then (q == 53925714) else (if q < 54653905 then (q == 54483807) else (q == 54653905)))) else (if q < 57633284 then (if q < 56450798 then (q == 55666293) else (if q < 57132947 then (q == 56450798) else (q == 57132947))) else (if q < 60229144 then (if q < 59216756 then (q == 57633284) else (q == 59216756)) else (if q < 62196135 then (q == 60229144) else (q == 62196135))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 252235976 21207529 hit5) (upCost.drop 0) 5 73577978 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 14) 2 62196135 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 14) 1 42664182 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 13) 2 62196135 0 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 62196135 0 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 62196135 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 13) 1 42963701 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 12) 2 62196135 0 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 62196135 0 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 62196135 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 12) 1 43455154 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 11) 2 62196135 0 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 62196135 0 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 62196135 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 11) 1 44000490 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 10) 2 62196135 0 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 62196135 0 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 62196135 0
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 10) 1 44194896 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 9) 2 62196135 0 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 62196135 0 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 62196135 0
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 9) 1 45268147 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 8) 2 62196135 0 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 2 62196135 0 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 2 62196135 0
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 8) 1 45504083 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 7) 2 62196135 0 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 2 62196135 0 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 2 62196135 0
    (by decide) (by decide) down5Chunk12 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 7) 1 45998460 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 6) 2 62196135 0 = false := by
  change scan (hit5) (16197675 :: downCost.drop 7) 2 62196135 0 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 7) 2 62196135 0
    (by decide) (by decide) down5Chunk14 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 6) 1 46257213 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 5) 2 62196135 0 = false := by
  change scan (hit5) (15938922 :: downCost.drop 6) 2 62196135 0 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 6) 2 62196135 0
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 5) 1 47981714 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 4) 2 62196135 0 = false := by
  change scan (hit5) (14214421 :: downCost.drop 5) 2 62196135 0 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 5) 2 62196135 0
    (by decide) (by decide) down5Chunk18 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 4) 1 50026939 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 3) 2 62196135 0 = false := by
  change scan (hit5) (12169196 :: downCost.drop 4) 2 62196135 0 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 4) 2 62196135 0
    (by decide) (by decide) down5Chunk20 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 3) 1 50786374 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 2) 2 62196135 0 = false := by
  change scan (hit5) (11409761 :: downCost.drop 3) 2 62196135 0 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 3) 2 62196135 0
    (by decide) (by decide) down5Chunk22 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 2) 1 51181460 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 1) 2 62196135 0 = false := by
  change scan (hit5) (11014675 :: downCost.drop 2) 2 62196135 0 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 2) 2 62196135 0
    (by decide) (by decide) down5Chunk24 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 1) 1 52003281 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 2 62196135 0 = false := by
  change scan (hit5) (10192854 :: downCost.drop 1) 2 62196135 0 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 1) 2 62196135 0
    (by decide) (by decide) down5Chunk26 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 252235976 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 252235976 94785507 2 5 21207529 32589372 downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([10192854,11014675] : List ℕ).toFinset downCost.toFinset 2 11014675 21207529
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1.H3 := SparseExchangePoints.answer
