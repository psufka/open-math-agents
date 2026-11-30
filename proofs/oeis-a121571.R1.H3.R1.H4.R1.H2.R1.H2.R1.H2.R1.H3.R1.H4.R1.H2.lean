import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1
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


private theorem scan_reassemble (hit : ℕ → Bool) (x : ℕ) (xs : List ℕ) (k cap acc : ℕ)
    (notZero : k ≠ 0) (enough : ¬ cap < k*x)
    (skipNoHit : scan hit xs k cap acc = false)
    (takeNoHit : scan hit xs (k-1) (cap-x) (acc+x) = false) :
    scan hit (x::xs) k cap acc = false := by
  rw [scan,if_neg notZero,if_neg enough,skipNoHit,takeNoHit] <;> rfl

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

end SparseExchangePoints

namespace SparseExchangePoints
open Finset
private def downCost : List ℕ := [2136459,2531545,3290980,5336205,7060706,7319459,7813836,8049772,9123023,9317429,9862765,10354218,10653737,11063481,11428846,11541351,12039615,12127222,12367953,12511100,12915672,13006877,13048871,13126074,13161451,13226164,13333610,13397293,13432744,13476710,13489154,13511073,13537345,13544547,13562159,13574704,13580791,13583262,13587227,13591188,13592089,13593870,13594493,13594688,13594917,13594975,13595026]
private def upCost : List ℕ := [460808,2942989,4581924,6339758,8222107,8878216,10935545,12383462,13130997,17113509,23416939,25383930,26396318,28480127,36420017,40146288,46814661,48219479,51102476,55614598,61992992,67058625,72374701,76061892,81813485,89907451,94142304,103000518,114828567,117298181,130184752,132872152,141160730,146878589,155750644,168146234,174593195,177880248,184583347,205751516,220776358,228571833,244744539,253128106,266083983,293405866,298147105,343330663,359430071,387465139,405027243,423159902,429333021,448245460,481104113,501642544,522813954,530013974,552049404,574748053,590255442,598123097,646955722,689834948,698655279,716544526,744007611,772238243,781821465,841174460,861677765,893121577,936355403,992550559,1039272413,1099941112,1150333730,1189236087,1229105575,1256230374,1311809664,1354676449,1383826350]
private def queries : List ℕ := [128423605,130893219,143779790,146467190,154755768,160473627,169345682,181741272,188188233]

set_option maxRecDepth 30000 in
private theorem downOrder : downCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
private theorem upOrder : upCost.Pairwise (· ≤ ·) := by decide +kernel
private theorem qBound : ∀ q ∈ queries, q ≤ 126065450+62122783 := by decide +kernel

private theorem floor (u v : Finset ℕ) (j edge ans : ℕ)
    (shape : u.card=j) (val : (∑ i ∈ u,i)=ans)
    (inside : ∀ i∈u, i≤edge) (outside : ∀ i∈v\u, edge ≤ i)
    (s : Finset ℕ) (sub : s ⊆ v) (hc : s.card=j) :
    ans ≤ ∑ i ∈ s,i := by
  rw [← val]
  exact FourthRep.minimum_sum u s id edge inside
    (fun i hi => outside i (Finset.mem_sdiff.mpr ⟨sub (Finset.mem_sdiff.mp hi).1,(Finset.mem_sdiff.mp hi).2⟩))
    (by omega)


private def hit5 (q : ℕ) : Bool := (if q < 18937735 then (if q < 15564154 then (if q < 14615860 then (if q < 13824052 then (if q < 13490317 then (if q < 13381840 then (if q < 13337437 then (if q < 13301522 then (q == 13297198) else (q == 13301522)) else (if q < 13346786 then (q == 13337437) else (if q < 13374304 then (q == 13346786) else (q == 13374304)))) else (if q < 13481046 then (if q < 13406752 then (q == 13381840) else (if q < 13436459 then (q == 13406752) else (q == 13436459))) else (if q < 13481723 then (q == 13481046) else (if q < 13482781 then (q == 13481723) else (q == 13482781))))) else (if q < 13625254 then (if q < 13575063 then (if q < 13537323 then (q == 13490317) else (q == 13537323)) else (if q < 13611439 then (q == 13575063) else (if q < 13615302 then (q == 13611439) else (q == 13615302)))) else (if q < 13732727 then (if q < 13639387 then (q == 13625254) else (if q < 13706247 then (q == 13639387) else (q == 13706247))) else (if q < 13750043 then (q == 13732727) else (if q < 13806320 then (q == 13750043) else (q == 13806320)))))) else (if q < 14173648 then (if q < 14042644 then (if q < 13907707 then (if q < 13891513 then (q == 13824052) else (q == 13891513)) else (if q < 13955717 then (q == 13907707) else (if q < 14030117 then (q == 13955717) else (q == 14030117)))) else (if q < 14151121 then (if q < 14049057 then (q == 14042644) else (if q < 14080308 then (q == 14049057) else (q == 14080308))) else (if q < 14160510 then (q == 14151121) else (if q < 14166112 then (q == 14160510) else (q == 14166112))))) else (if q < 14507383 then (if q < 14362356 then (if q < 14307497 then (q == 14173648) else (q == 14307497)) else (if q < 14373123 then (q == 14362356) else (if q < 14504788 then (q == 14373123) else (q == 14504788)))) else (if q < 14547622 then (if q < 14509118 then (q == 14507383) else (if q < 14516654 then (q == 14509118) else (q == 14516654))) else (if q < 14585362 then (q == 14547622) else (if q < 14598128 then (q == 14585362) else (q == 14598128))))))) else (if q < 15073171 then (if q < 14829757 then (if q < 14736417 then (if q < 14648319 then (if q < 14639048 then (q == 14615860) else (q == 14639048)) else (if q < 14651775 then (q == 14648319) else (if q < 14686226 then (q == 14651775) else (q == 14686226)))) else (if q < 14807230 then (if q < 14745115 then (q == 14736417) else (if q < 14776380 then (q == 14745115) else (q == 14776380))) else (if q < 14816619 then (q == 14807230) else (if q < 14822221 then (q == 14816619) else (q == 14822221))))) else (if q < 14925777 then (if q < 14884857 then (if q < 14847117 then (q == 14829757) else (q == 14847117)) else (if q < 14908045 then (q == 14884857) else (if q < 14920095 then (q == 14908045) else (q == 14920095)))) else (if q < 15019117 then (if q < 14929640 then (q == 14925777) else (if q < 14982054 then (q == 14929640) else (q == 14982054))) else (if q < 15055032 then (q == 15019117) else (if q < 15059356 then (q == 15055032) else (q == 15059356)))))) else (if q < 15256653 then (if q < 15160897 then (if q < 15104620 then (if q < 15075394 then (q == 15073171) else (q == 15075394)) else (if q < 15120658 then (q == 15104620) else (if q < 15121716 then (q == 15120658) else (q == 15121716)))) else (if q < 15248151 then (if q < 15163509 then (q == 15160897) else (if q < 15197960 then (q == 15163509) else (q == 15197960))) else (if q < 15250374 then (q == 15248151) else (if q < 15254237 then (q == 15250374) else (q == 15254237))))) else (if q < 15363395 then (if q < 15295157 then (if q < 15264189 then (q == 15256653) else (if q < 15271969 then (q == 15264189) else (q == 15271969))) else (if q < 15304428 then (q == 15295157) else (if q < 15332897 then (q == 15304428) else (q == 15332897)))) else (if q < 15490561 then (if q < 15403634 then (q == 15363395) else (if q < 15464081 then (q == 15403634) else (q == 15464081))) else (if q < 15493788 then (q == 15490561) else (if q < 15540966 then (q == 15493788) else (q == 15540966)))))))) else (if q < 17130500 then (if q < 16568575 then (if q < 16130957 then (if q < 15675226 then (if q < 15594652 then (if q < 15581886 then (q == 15564154) else (q == 15581886)) else (if q < 15632392 then (q == 15594652) else (if q < 15672631 then (q == 15632392) else (q == 15672631)))) else (if q < 15819618 then (if q < 15790056 then (q == 15675226) else (if q < 15806891 then (q == 15790056) else (q == 15806891))) else (if q < 16019504 then (q == 15819618) else (if q < 16120190 then (q == 16019504) else (q == 16120190))))) else (if q < 16355962 then (if q < 16224297 then (if q < 16149897 then (q == 16130957) else (q == 16149897)) else (if q < 16274488 then (q == 16224297) else (if q < 16288501 then (q == 16274488) else (q == 16288501)))) else (if q < 16446165 then (if q < 16373694 then (q == 16355962) else (if q < 16429971 then (q == 16373694) else (q == 16429971))) else (if q < 16502949 then (q == 16446165) else (if q < 16564712 then (q == 16502949) else (q == 16564712)))))) else (if q < 16878492 then (if q < 16698968 then (if q < 16618766 then (if q < 16604951 then (q == 16568575) else (q == 16604951)) else (if q < 16642691 then (q == 16618766) else (if q < 16698291 then (q == 16642691) else (q == 16698291)))) else (if q < 16743555 then (if q < 16704570 then (q == 16698968) else (if q < 16712106 then (q == 16704570) else (q == 16712106))) else (if q < 16802444 then (q == 16743555) else (if q < 16833228 then (q == 16802444) else (q == 16833228))))) else (if q < 17012071 then (if q < 16941705 then (if q < 16879550 then (q == 16878492) else (if q < 16887086 then (q == 16879550) else (q == 16887086))) else (if q < 16971832 then (q == 16941705) else (if q < 16986969 then (q == 16971832) else (q == 16986969)))) else (if q < 17042569 then (if q < 17022023 then (q == 17012071) else (if q < 17029803 then (q == 17022023) else (q == 17029803))) else (if q < 17080309 then (q == 17042569) else (if q < 17121229 then (q == 17080309) else (q == 17121229))))))) else (if q < 17788832 then (if q < 17458553 then (if q < 17311566 then (if q < 17177506 then (if q < 17132723 then (q == 17130500) else (q == 17132723)) else (if q < 17220821 then (q == 17177506) else (if q < 17298800 then (q == 17220821) else (q == 17298800)))) else (if q < 17390226 then (if q < 17329298 then (q == 17311566) else (if q < 17352486 then (q == 17329298) else (q == 17352486))) else (if q < 17445826 then (q == 17390226) else (if q < 17446503 then (q == 17445826) else (q == 17446503))))) else (if q < 17643078 then (if q < 17547890 then (if q < 17464235 then (q == 17458553) else (q == 17464235)) else (if q < 17557575 then (q == 17547890) else (if q < 17597814 then (q == 17557575) else (q == 17597814)))) else (if q < 17736418 then (if q < 17689240 then (q == 17643078) else (if q < 17732555 then (q == 17689240) else (q == 17732555))) else (if q < 17777338 then (q == 17736418) else (if q < 17786609 then (q == 17777338) else (q == 17786609)))))) else (if q < 18560278 then (if q < 18203999 then (if q < 18012629 then (if q < 18002539 then (q == 17788832) else (q == 18002539)) else (if q < 18046335 then (q == 18012629) else (if q < 18076833 then (q == 18046335) else (q == 18076833)))) else (if q < 18345349 then (if q < 18281626 then (q == 18203999) else (if q < 18326409 then (q == 18281626) else (q == 18326409))) else (if q < 18469940 then (q == 18345349) else (if q < 18487300 then (q == 18469940) else (q == 18487300))))) else (if q < 18769435 then (if q < 18668738 then (if q < 18580640 then (q == 18560278) else (if q < 18625904 then (q == 18580640) else (q == 18625904))) else (if q < 18760164 then (q == 18668738) else (if q < 18761899 then (q == 18760164) else (q == 18761899)))) else (if q < 18890557 then (if q < 18800403 then (q == 18769435) else (if q < 18838143 then (q == 18800403) else (q == 18838143))) else (if q < 18894420 then (q == 18890557) else (if q < 18912152 then (q == 18894420) else (q == 18912152))))))))) else (if q < 23396190 then (if q < 20994583 then (if q < 19659687 then (if q < 19282013 then (if q < 19143409 then (if q < 19069400 then (if q < 19029161 then (q == 18937735) else (q == 19029161)) else (if q < 19087132 then (q == 19069400) else (if q < 19103170 then (q == 19087132) else (q == 19103170)))) else (if q < 19216387 then (if q < 19180472 then (q == 19143409) else (if q < 19181149 then (q == 19180472) else (q == 19181149))) else (if q < 19234835 then (q == 19216387) else (if q < 19236749 then (q == 19234835) else (q == 19236749))))) else (if q < 19425544 then (if q < 19328175 then (if q < 19315409 then (q == 19282013) else (q == 19315409)) else (if q < 19416273 then (q == 19328175) else (if q < 19418008 then (q == 19416273) else (q == 19418008)))) else (if q < 19546666 then (if q < 19494252 then (q == 19425544) else (if q < 19524750 then (q == 19494252) else (q == 19524750))) else (if q < 19614904 then (q == 19546666) else (if q < 19655143 then (q == 19614904) else (q == 19655143)))))) else (if q < 20383738 then (if q < 19928007 then (if q < 19793747 then (if q < 19685270 then (q == 19659687) else (q == 19685270)) else (if q < 19834667 then (q == 19793747) else (if q < 19890944 then (q == 19834667) else (q == 19890944)))) else (if q < 20086348 then (if q < 19928684 then (q == 19928007) else (if q < 19984284 then (q == 19928684) else (q == 19984284))) else (if q < 20271013 then (q == 20086348) else (if q < 20338474 then (q == 20271013) else (q == 20338474))))) else (if q < 20726067 then (if q < 20527269 then (if q < 20402678 then (q == 20383738) else (if q < 20477078 then (q == 20402678) else (q == 20477078))) else (if q < 20551087 then (q == 20527269) else (if q < 20682752 then (q == 20551087) else (q == 20682752)))) else (if q < 20951749 then (if q < 20820084 then (q == 20726067) else (if q < 20861004 then (q == 20820084) else (q == 20861004))) else (if q < 20954344 then (q == 20951749) else (if q < 20969481 then (q == 20954344) else (q == 20969481))))))) else (if q < 21810356 then (if q < 21372738 then (if q < 21133187 then (if q < 21062821 then (if q < 21039847 then (q == 20994583) else (q == 21039847)) else (if q < 21086009 then (q == 21062821) else (if q < 21098736 then (q == 21086009) else (q == 21098736)))) else (if q < 21294078 then (if q < 21183378 then (q == 21133187) else (if q < 21282584 then (q == 21183378) else (q == 21282584))) else (if q < 21298622 then (q == 21294078) else (if q < 21338861 then (q == 21298622) else (q == 21338861))))) else (if q < 21567619 then (if q < 21429015 then (if q < 21376601 then (q == 21372738) else (q == 21376601)) else (if q < 21473602 then (q == 21429015) else (if q < 21551581 then (q == 21473602) else (q == 21551581)))) else (if q < 21717016 then (if q < 21607858 then (q == 21567619) else (if q < 21625590 then (q == 21607858) else (q == 21625590))) else (if q < 21718930 then (q == 21717016) else (if q < 21742118 then (q == 21718930) else (q == 21742118)))))) else (if q < 22921519 then (if q < 22373125 then (if q < 22028847 then (if q < 21850595 then (q == 21810356) else (q == 21850595)) else (if q < 22041613 then (q == 22028847) else (if q < 22308921 then (q == 22041613) else (q == 22308921)))) else (if q < 22608416 then (if q < 22466465 then (q == 22373125) else (if q < 22577918 then (q == 22466465) else (q == 22577918))) else (if q < 22820655 then (q == 22608416) else (if q < 22876932 then (q == 22820655) else (q == 22876932))))) else (if q < 23065727 then (if q < 23015536 then (if q < 22922196 then (q == 22921519) else (if q < 23011673 then (q == 22922196) else (q == 23011673))) else (if q < 23051912 then (q == 23015536) else (if q < 23056456 then (q == 23051912) else (q == 23056456)))) else (if q < 23264525 then (if q < 23164933 then (q == 23065727) else (if q < 23190516 then (q == 23164933) else (q == 23190516))) else (if q < 23325453 then (q == 23264525) else (if q < 23355951 then (q == 23325453) else (q == 23355951)))))))) else (if q < 27173028 then (if q < 25113785 then (if q < 24012060 then (if q < 23624467 then (if q < 23476764 then (if q < 23433930 then (q == 23396190) else (q == 23433930)) else (if q < 23489530 then (q == 23476764) else (if q < 23568190 then (q == 23489530) else (q == 23568190)))) else (if q < 23799447 then (if q < 23667782 then (q == 23624467) else (if q < 23776259 then (q == 23667782) else (q == 23776259))) else (if q < 23821042 then (q == 23799447) else (if q < 23911196 then (q == 23821042) else (q == 23911196))))) else (if q < 24523794 then (if q < 24224299 then (if q < 24090039 then (q == 24012060) else (q == 24090039)) else (if q < 24366250 then (q == 24224299) else (if q < 24459590 then (q == 24366250) else (q == 24459590)))) else (if q < 24934261 then (if q < 24773370 then (q == 24523794) else (if q < 24803868 then (q == 24773370) else (q == 24803868))) else (if q < 25022359 then (q == 24934261) else (if q < 25072865 then (q == 25022359) else (q == 25072865)))))) else (if q < 25769894 then (if q < 25459977 then (if q < 25207125 then (if q < 25115699 then (q == 25113785) else (q == 25115699)) else (if q < 25247364 then (q == 25207125) else (if q < 25359113 then (q == 25247364) else (q == 25359113)))) else (if q < 25590370 then (if q < 25534093 then (q == 25459977) else (if q < 25550131 then (q == 25534093) else (q == 25550131))) else (if q < 25681796 then (q == 25590370) else (if q < 25728974 then (q == 25681796) else (q == 25728974))))) else (if q < 26337905 then (if q < 25971711 then (if q < 25863234 then (q == 25769894) else (if q < 25878371 then (q == 25863234) else (q == 25878371))) else (if q < 26106648 then (q == 25971711) else (if q < 26281628 then (q == 26106648) else (q == 26281628)))) else (if q < 26904708 then (if q < 26561702 then (q == 26337905) else (if q < 26830699 then (q == 26561702) else (q == 26830699))) else (if q < 26998048 then (q == 26904708) else (if q < 27129713 then (q == 26998048) else (q == 27129713))))))) else (if q < 29711486 then (if q < 28072551 then (if q < 27517306 then (if q < 27307965 then (if q < 27217811 then (q == 27173028) else (q == 27217811)) else (if q < 27416442 then (q == 27307965) else (if q < 27486808 then (q == 27416442) else (q == 27486808)))) else (if q < 27745583 then (if q < 27652243 then (q == 27517306) else (if q < 27729545 then (q == 27652243) else (q == 27729545))) else (if q < 27785822 then (q == 27745583) else (if q < 27920563 then (q == 27785822) else (q == 27920563))))) else (if q < 29100160 then (if q < 28755882 then (if q < 28163977 then (q == 28072551) else (q == 28163977)) else (if q < 28820086 then (q == 28755882) else (if q < 29055377 then (q == 28820086) else (q == 29055377)))) else (if q < 29369157 then (if q < 29275140 then (q == 29100160) else (if q < 29368480 then (q == 29275140) else (q == 29368480))) else (if q < 29503417 then (q == 29369157) else (if q < 29611894 then (q == 29503417) else (q == 29611894)))))) else (if q < 31906938 then (if q < 30813211 then (if q < 29843151 then (if q < 29802912 then (q == 29711486) else (q == 29802912)) else (if q < 30268003 then (q == 29843151) else (if q < 30459021 then (q == 30268003) else (q == 30459021)))) else (if q < 31469320 then (if q < 31157489 then (q == 30813211) else (if q < 31250829 then (q == 31157489) else (q == 31250829))) else (if q < 31560746 then (q == 31469320) else (if q < 31813598 then (q == 31560746) else (q == 31813598))))) else (if q < 33964267 then (if q < 33008663 then (if q < 32216855 then (q == 31906938) else (if q < 32325332 then (q == 32216855) else (q == 32325332))) else (if q < 33351669 then (q == 33008663) else (if q < 33664772 then (q == 33351669) else (q == 33664772)))) else (if q < 35722101 then (if q < 34099204 then (q == 33964267) else (if q < 35547121 then (q == 34099204) else (q == 35547121))) else (if q < 37604450 then (q == 35722101) else (if q < 38260559 then (q == 37604450) else (q == 38260559))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkUp5 : scan (rejectedDemand queries 127380088 13295189 hit5) upCost 5 47512956 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part0 : scan hit5 (downCost.drop 5) 4 38260559 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part1 : scan hit5 (downCost.drop 5) 3 31199853 7060706 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part2 : scan hit5 (downCost.drop 4) 4 38260559 0 = false := by
  change scan hit5 (7060706 :: downCost.drop 5) 4 38260559 0 = false
  exact scan_reassemble hit5 7060706 (downCost.drop 5) 4 38260559 0
    (by decide) (by decide) checkDown5Part0 checkDown5Part1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part3 : scan hit5 (downCost.drop 7) 3 32924354 5336205 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part4 : scan hit5 (downCost.drop 7) 2 25110518 13150041 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part5 : scan hit5 (downCost.drop 6) 3 32924354 5336205 = false := by
  change scan hit5 (7813836 :: downCost.drop 7) 3 32924354 5336205 = false
  exact scan_reassemble hit5 7813836 (downCost.drop 7) 3 32924354 5336205
    (by decide) (by decide) checkDown5Part3 checkDown5Part4

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part6 : scan hit5 (downCost.drop 6) 2 25604895 12655664 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part7 : scan hit5 (downCost.drop 5) 3 32924354 5336205 = false := by
  change scan hit5 (7319459 :: downCost.drop 6) 3 32924354 5336205 = false
  exact scan_reassemble hit5 7319459 (downCost.drop 6) 3 32924354 5336205
    (by decide) (by decide) checkDown5Part5 checkDown5Part6

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part8 : scan hit5 (downCost.drop 5) 2 25863648 12396911 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part9 : scan hit5 (downCost.drop 4) 3 32924354 5336205 = false := by
  change scan hit5 (7060706 :: downCost.drop 5) 3 32924354 5336205 = false
  exact scan_reassemble hit5 7060706 (downCost.drop 5) 3 32924354 5336205
    (by decide) (by decide) checkDown5Part7 checkDown5Part8

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part10 : scan hit5 (downCost.drop 3) 4 38260559 0 = false := by
  change scan hit5 (5336205 :: downCost.drop 4) 4 38260559 0 = false
  exact scan_reassemble hit5 5336205 (downCost.drop 4) 4 38260559 0
    (by decide) (by decide) checkDown5Part2 checkDown5Part9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part11 : scan hit5 (downCost.drop 9) 3 34969579 3290980 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part12 : scan hit5 (downCost.drop 9) 2 25846556 12414003 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part13 : scan hit5 (downCost.drop 8) 3 34969579 3290980 = false := by
  change scan hit5 (9123023 :: downCost.drop 9) 3 34969579 3290980 = false
  exact scan_reassemble hit5 9123023 (downCost.drop 9) 3 34969579 3290980
    (by decide) (by decide) checkDown5Part11 checkDown5Part12

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part14 : scan hit5 (downCost.drop 8) 2 26919807 11340752 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part15 : scan hit5 (downCost.drop 7) 3 34969579 3290980 = false := by
  change scan hit5 (8049772 :: downCost.drop 8) 3 34969579 3290980 = false
  exact scan_reassemble hit5 8049772 (downCost.drop 8) 3 34969579 3290980
    (by decide) (by decide) checkDown5Part13 checkDown5Part14

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part16 : scan hit5 (downCost.drop 10) 2 27155743 11104816 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part17 : scan hit5 (downCost.drop 10) 1 17838314 20422245 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part18 : scan hit5 (downCost.drop 9) 2 27155743 11104816 = false := by
  change scan hit5 (9317429 :: downCost.drop 10) 2 27155743 11104816 = false
  exact scan_reassemble hit5 9317429 (downCost.drop 10) 2 27155743 11104816
    (by decide) (by decide) checkDown5Part16 checkDown5Part17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part19 : scan hit5 (downCost.drop 9) 1 18032720 20227839 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part20 : scan hit5 (downCost.drop 8) 2 27155743 11104816 = false := by
  change scan hit5 (9123023 :: downCost.drop 9) 2 27155743 11104816 = false
  exact scan_reassemble hit5 9123023 (downCost.drop 9) 2 27155743 11104816
    (by decide) (by decide) checkDown5Part18 checkDown5Part19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part21 : scan hit5 (downCost.drop 8) 1 19105971 19154588 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part22 : scan hit5 (downCost.drop 7) 2 27155743 11104816 = false := by
  change scan hit5 (8049772 :: downCost.drop 8) 2 27155743 11104816 = false
  exact scan_reassemble hit5 8049772 (downCost.drop 8) 2 27155743 11104816
    (by decide) (by decide) checkDown5Part20 checkDown5Part21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part23 : scan hit5 (downCost.drop 6) 3 34969579 3290980 = false := by
  change scan hit5 (7813836 :: downCost.drop 7) 3 34969579 3290980 = false
  exact scan_reassemble hit5 7813836 (downCost.drop 7) 3 34969579 3290980
    (by decide) (by decide) checkDown5Part15 checkDown5Part22

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part24 : scan hit5 (downCost.drop 13) 2 27650120 10610439 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part25 : scan hit5 (downCost.drop 13) 1 16996383 21264176 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part26 : scan hit5 (downCost.drop 12) 2 27650120 10610439 = false := by
  change scan hit5 (10653737 :: downCost.drop 13) 2 27650120 10610439 = false
  exact scan_reassemble hit5 10653737 (downCost.drop 13) 2 27650120 10610439
    (by decide) (by decide) checkDown5Part24 checkDown5Part25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part27 : scan hit5 (downCost.drop 12) 1 17295902 20964657 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part28 : scan hit5 (downCost.drop 11) 2 27650120 10610439 = false := by
  change scan hit5 (10354218 :: downCost.drop 12) 2 27650120 10610439 = false
  exact scan_reassemble hit5 10354218 (downCost.drop 12) 2 27650120 10610439
    (by decide) (by decide) checkDown5Part26 checkDown5Part27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part29 : scan hit5 (downCost.drop 11) 1 17787355 20473204 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part30 : scan hit5 (downCost.drop 10) 2 27650120 10610439 = false := by
  change scan hit5 (9862765 :: downCost.drop 11) 2 27650120 10610439 = false
  exact scan_reassemble hit5 9862765 (downCost.drop 11) 2 27650120 10610439
    (by decide) (by decide) checkDown5Part28 checkDown5Part29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part31 : scan hit5 (downCost.drop 10) 1 18332691 19927868 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part32 : scan hit5 (downCost.drop 9) 2 27650120 10610439 = false := by
  change scan hit5 (9317429 :: downCost.drop 10) 2 27650120 10610439 = false
  exact scan_reassemble hit5 9317429 (downCost.drop 10) 2 27650120 10610439
    (by decide) (by decide) checkDown5Part30 checkDown5Part31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part33 : scan hit5 (downCost.drop 9) 1 18527097 19733462 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part34 : scan hit5 (downCost.drop 8) 2 27650120 10610439 = false := by
  change scan hit5 (9123023 :: downCost.drop 9) 2 27650120 10610439 = false
  exact scan_reassemble hit5 9123023 (downCost.drop 9) 2 27650120 10610439
    (by decide) (by decide) checkDown5Part32 checkDown5Part33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part35 : scan hit5 (downCost.drop 8) 1 19600348 18660211 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part36 : scan hit5 (downCost.drop 7) 2 27650120 10610439 = false := by
  change scan hit5 (8049772 :: downCost.drop 8) 2 27650120 10610439 = false
  exact scan_reassemble hit5 8049772 (downCost.drop 8) 2 27650120 10610439
    (by decide) (by decide) checkDown5Part34 checkDown5Part35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part37 : scan hit5 (downCost.drop 7) 1 19836284 18424275 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part38 : scan hit5 (downCost.drop 6) 2 27650120 10610439 = false := by
  change scan hit5 (7813836 :: downCost.drop 7) 2 27650120 10610439 = false
  exact scan_reassemble hit5 7813836 (downCost.drop 7) 2 27650120 10610439
    (by decide) (by decide) checkDown5Part36 checkDown5Part37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part39 : scan hit5 (downCost.drop 5) 3 34969579 3290980 = false := by
  change scan hit5 (7319459 :: downCost.drop 6) 3 34969579 3290980 = false
  exact scan_reassemble hit5 7319459 (downCost.drop 6) 3 34969579 3290980
    (by decide) (by decide) checkDown5Part23 checkDown5Part38

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part40 : scan hit5 (downCost.drop 13) 2 27908873 10351686 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part41 : scan hit5 (downCost.drop 13) 1 17255136 21005423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part42 : scan hit5 (downCost.drop 12) 2 27908873 10351686 = false := by
  change scan hit5 (10653737 :: downCost.drop 13) 2 27908873 10351686 = false
  exact scan_reassemble hit5 10653737 (downCost.drop 13) 2 27908873 10351686
    (by decide) (by decide) checkDown5Part40 checkDown5Part41

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part43 : scan hit5 (downCost.drop 12) 1 17554655 20705904 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part44 : scan hit5 (downCost.drop 11) 2 27908873 10351686 = false := by
  change scan hit5 (10354218 :: downCost.drop 12) 2 27908873 10351686 = false
  exact scan_reassemble hit5 10354218 (downCost.drop 12) 2 27908873 10351686
    (by decide) (by decide) checkDown5Part42 checkDown5Part43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part45 : scan hit5 (downCost.drop 11) 1 18046108 20214451 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part46 : scan hit5 (downCost.drop 10) 2 27908873 10351686 = false := by
  change scan hit5 (9862765 :: downCost.drop 11) 2 27908873 10351686 = false
  exact scan_reassemble hit5 9862765 (downCost.drop 11) 2 27908873 10351686
    (by decide) (by decide) checkDown5Part44 checkDown5Part45

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part47 : scan hit5 (downCost.drop 10) 1 18591444 19669115 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part48 : scan hit5 (downCost.drop 9) 2 27908873 10351686 = false := by
  change scan hit5 (9317429 :: downCost.drop 10) 2 27908873 10351686 = false
  exact scan_reassemble hit5 9317429 (downCost.drop 10) 2 27908873 10351686
    (by decide) (by decide) checkDown5Part46 checkDown5Part47

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part49 : scan hit5 (downCost.drop 9) 1 18785850 19474709 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part50 : scan hit5 (downCost.drop 8) 2 27908873 10351686 = false := by
  change scan hit5 (9123023 :: downCost.drop 9) 2 27908873 10351686 = false
  exact scan_reassemble hit5 9123023 (downCost.drop 9) 2 27908873 10351686
    (by decide) (by decide) checkDown5Part48 checkDown5Part49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part51 : scan hit5 (downCost.drop 8) 1 19859101 18401458 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part52 : scan hit5 (downCost.drop 7) 2 27908873 10351686 = false := by
  change scan hit5 (8049772 :: downCost.drop 8) 2 27908873 10351686 = false
  exact scan_reassemble hit5 8049772 (downCost.drop 8) 2 27908873 10351686
    (by decide) (by decide) checkDown5Part50 checkDown5Part51

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part53 : scan hit5 (downCost.drop 7) 1 20095037 18165522 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part54 : scan hit5 (downCost.drop 6) 2 27908873 10351686 = false := by
  change scan hit5 (7813836 :: downCost.drop 7) 2 27908873 10351686 = false
  exact scan_reassemble hit5 7813836 (downCost.drop 7) 2 27908873 10351686
    (by decide) (by decide) checkDown5Part52 checkDown5Part53

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part55 : scan hit5 (downCost.drop 6) 1 20589414 17671145 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part56 : scan hit5 (downCost.drop 5) 2 27908873 10351686 = false := by
  change scan hit5 (7319459 :: downCost.drop 6) 2 27908873 10351686 = false
  exact scan_reassemble hit5 7319459 (downCost.drop 6) 2 27908873 10351686
    (by decide) (by decide) checkDown5Part54 checkDown5Part55

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part57 : scan hit5 (downCost.drop 4) 3 34969579 3290980 = false := by
  change scan hit5 (7060706 :: downCost.drop 5) 3 34969579 3290980 = false
  exact scan_reassemble hit5 7060706 (downCost.drop 5) 3 34969579 3290980
    (by decide) (by decide) checkDown5Part39 checkDown5Part56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part58 : scan hit5 (downCost.drop 13) 2 29633374 8627185 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part59 : scan hit5 (downCost.drop 13) 1 18979637 19280922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part60 : scan hit5 (downCost.drop 12) 2 29633374 8627185 = false := by
  change scan hit5 (10653737 :: downCost.drop 13) 2 29633374 8627185 = false
  exact scan_reassemble hit5 10653737 (downCost.drop 13) 2 29633374 8627185
    (by decide) (by decide) checkDown5Part58 checkDown5Part59

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part61 : scan hit5 (downCost.drop 12) 1 19279156 18981403 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part62 : scan hit5 (downCost.drop 11) 2 29633374 8627185 = false := by
  change scan hit5 (10354218 :: downCost.drop 12) 2 29633374 8627185 = false
  exact scan_reassemble hit5 10354218 (downCost.drop 12) 2 29633374 8627185
    (by decide) (by decide) checkDown5Part60 checkDown5Part61

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part63 : scan hit5 (downCost.drop 11) 1 19770609 18489950 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part64 : scan hit5 (downCost.drop 10) 2 29633374 8627185 = false := by
  change scan hit5 (9862765 :: downCost.drop 11) 2 29633374 8627185 = false
  exact scan_reassemble hit5 9862765 (downCost.drop 11) 2 29633374 8627185
    (by decide) (by decide) checkDown5Part62 checkDown5Part63

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part65 : scan hit5 (downCost.drop 10) 1 20315945 17944614 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part66 : scan hit5 (downCost.drop 9) 2 29633374 8627185 = false := by
  change scan hit5 (9317429 :: downCost.drop 10) 2 29633374 8627185 = false
  exact scan_reassemble hit5 9317429 (downCost.drop 10) 2 29633374 8627185
    (by decide) (by decide) checkDown5Part64 checkDown5Part65

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part67 : scan hit5 (downCost.drop 9) 1 20510351 17750208 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part68 : scan hit5 (downCost.drop 8) 2 29633374 8627185 = false := by
  change scan hit5 (9123023 :: downCost.drop 9) 2 29633374 8627185 = false
  exact scan_reassemble hit5 9123023 (downCost.drop 9) 2 29633374 8627185
    (by decide) (by decide) checkDown5Part66 checkDown5Part67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part69 : scan hit5 (downCost.drop 8) 1 21583602 16676957 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part70 : scan hit5 (downCost.drop 7) 2 29633374 8627185 = false := by
  change scan hit5 (8049772 :: downCost.drop 8) 2 29633374 8627185 = false
  exact scan_reassemble hit5 8049772 (downCost.drop 8) 2 29633374 8627185
    (by decide) (by decide) checkDown5Part68 checkDown5Part69

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part71 : scan hit5 (downCost.drop 7) 1 21819538 16441021 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part72 : scan hit5 (downCost.drop 6) 2 29633374 8627185 = false := by
  change scan hit5 (7813836 :: downCost.drop 7) 2 29633374 8627185 = false
  exact scan_reassemble hit5 7813836 (downCost.drop 7) 2 29633374 8627185
    (by decide) (by decide) checkDown5Part70 checkDown5Part71

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part73 : scan hit5 (downCost.drop 6) 1 22313915 15946644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part74 : scan hit5 (downCost.drop 5) 2 29633374 8627185 = false := by
  change scan hit5 (7319459 :: downCost.drop 6) 2 29633374 8627185 = false
  exact scan_reassemble hit5 7319459 (downCost.drop 6) 2 29633374 8627185
    (by decide) (by decide) checkDown5Part72 checkDown5Part73

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part75 : scan hit5 (downCost.drop 5) 1 22572668 15687891 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part76 : scan hit5 (downCost.drop 4) 2 29633374 8627185 = false := by
  change scan hit5 (7060706 :: downCost.drop 5) 2 29633374 8627185 = false
  exact scan_reassemble hit5 7060706 (downCost.drop 5) 2 29633374 8627185
    (by decide) (by decide) checkDown5Part74 checkDown5Part75

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part77 : scan hit5 (downCost.drop 3) 3 34969579 3290980 = false := by
  change scan hit5 (5336205 :: downCost.drop 4) 3 34969579 3290980 = false
  exact scan_reassemble hit5 5336205 (downCost.drop 4) 3 34969579 3290980
    (by decide) (by decide) checkDown5Part57 checkDown5Part76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part78 : scan hit5 (downCost.drop 2) 4 38260559 0 = false := by
  change scan hit5 (3290980 :: downCost.drop 3) 4 38260559 0 = false
  exact scan_reassemble hit5 3290980 (downCost.drop 3) 4 38260559 0
    (by decide) (by decide) checkDown5Part10 checkDown5Part77

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part79 : scan hit5 (downCost.drop 10) 3 35729014 2531545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part80 : scan hit5 (downCost.drop 10) 2 26411585 11848974 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part81 : scan hit5 (downCost.drop 9) 3 35729014 2531545 = false := by
  change scan hit5 (9317429 :: downCost.drop 10) 3 35729014 2531545 = false
  exact scan_reassemble hit5 9317429 (downCost.drop 10) 3 35729014 2531545
    (by decide) (by decide) checkDown5Part79 checkDown5Part80

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part82 : scan hit5 (downCost.drop 9) 2 26605991 11654568 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part83 : scan hit5 (downCost.drop 8) 3 35729014 2531545 = false := by
  change scan hit5 (9123023 :: downCost.drop 9) 3 35729014 2531545 = false
  exact scan_reassemble hit5 9123023 (downCost.drop 9) 3 35729014 2531545
    (by decide) (by decide) checkDown5Part81 checkDown5Part82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part84 : scan hit5 (downCost.drop 13) 2 27679242 10581317 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part85 : scan hit5 (downCost.drop 13) 1 17025505 21235054 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part86 : scan hit5 (downCost.drop 12) 2 27679242 10581317 = false := by
  change scan hit5 (10653737 :: downCost.drop 13) 2 27679242 10581317 = false
  exact scan_reassemble hit5 10653737 (downCost.drop 13) 2 27679242 10581317
    (by decide) (by decide) checkDown5Part84 checkDown5Part85

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part87 : scan hit5 (downCost.drop 12) 1 17325024 20935535 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part88 : scan hit5 (downCost.drop 11) 2 27679242 10581317 = false := by
  change scan hit5 (10354218 :: downCost.drop 12) 2 27679242 10581317 = false
  exact scan_reassemble hit5 10354218 (downCost.drop 12) 2 27679242 10581317
    (by decide) (by decide) checkDown5Part86 checkDown5Part87

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part89 : scan hit5 (downCost.drop 11) 1 17816477 20444082 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part90 : scan hit5 (downCost.drop 10) 2 27679242 10581317 = false := by
  change scan hit5 (9862765 :: downCost.drop 11) 2 27679242 10581317 = false
  exact scan_reassemble hit5 9862765 (downCost.drop 11) 2 27679242 10581317
    (by decide) (by decide) checkDown5Part88 checkDown5Part89

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part91 : scan hit5 (downCost.drop 10) 1 18361813 19898746 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part92 : scan hit5 (downCost.drop 9) 2 27679242 10581317 = false := by
  change scan hit5 (9317429 :: downCost.drop 10) 2 27679242 10581317 = false
  exact scan_reassemble hit5 9317429 (downCost.drop 10) 2 27679242 10581317
    (by decide) (by decide) checkDown5Part90 checkDown5Part91

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part93 : scan hit5 (downCost.drop 9) 1 18556219 19704340 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part94 : scan hit5 (downCost.drop 8) 2 27679242 10581317 = false := by
  change scan hit5 (9123023 :: downCost.drop 9) 2 27679242 10581317 = false
  exact scan_reassemble hit5 9123023 (downCost.drop 9) 2 27679242 10581317
    (by decide) (by decide) checkDown5Part92 checkDown5Part93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part95 : scan hit5 (downCost.drop 7) 3 35729014 2531545 = false := by
  change scan hit5 (8049772 :: downCost.drop 8) 3 35729014 2531545 = false
  exact scan_reassemble hit5 8049772 (downCost.drop 8) 3 35729014 2531545
    (by decide) (by decide) checkDown5Part83 checkDown5Part94

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part96 : scan hit5 (downCost.drop 13) 2 27915178 10345381 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part97 : scan hit5 (downCost.drop 13) 1 17261441 20999118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part98 : scan hit5 (downCost.drop 12) 2 27915178 10345381 = false := by
  change scan hit5 (10653737 :: downCost.drop 13) 2 27915178 10345381 = false
  exact scan_reassemble hit5 10653737 (downCost.drop 13) 2 27915178 10345381
    (by decide) (by decide) checkDown5Part96 checkDown5Part97

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part99 : scan hit5 (downCost.drop 12) 1 17560960 20699599 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part100 : scan hit5 (downCost.drop 11) 2 27915178 10345381 = false := by
  change scan hit5 (10354218 :: downCost.drop 12) 2 27915178 10345381 = false
  exact scan_reassemble hit5 10354218 (downCost.drop 12) 2 27915178 10345381
    (by decide) (by decide) checkDown5Part98 checkDown5Part99

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part101 : scan hit5 (downCost.drop 11) 1 18052413 20208146 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part102 : scan hit5 (downCost.drop 10) 2 27915178 10345381 = false := by
  change scan hit5 (9862765 :: downCost.drop 11) 2 27915178 10345381 = false
  exact scan_reassemble hit5 9862765 (downCost.drop 11) 2 27915178 10345381
    (by decide) (by decide) checkDown5Part100 checkDown5Part101

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part103 : scan hit5 (downCost.drop 10) 1 18597749 19662810 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part104 : scan hit5 (downCost.drop 9) 2 27915178 10345381 = false := by
  change scan hit5 (9317429 :: downCost.drop 10) 2 27915178 10345381 = false
  exact scan_reassemble hit5 9317429 (downCost.drop 10) 2 27915178 10345381
    (by decide) (by decide) checkDown5Part102 checkDown5Part103

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part105 : scan hit5 (downCost.drop 9) 1 18792155 19468404 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part106 : scan hit5 (downCost.drop 8) 2 27915178 10345381 = false := by
  change scan hit5 (9123023 :: downCost.drop 9) 2 27915178 10345381 = false
  exact scan_reassemble hit5 9123023 (downCost.drop 9) 2 27915178 10345381
    (by decide) (by decide) checkDown5Part104 checkDown5Part105

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part107 : scan hit5 (downCost.drop 8) 1 19865406 18395153 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part108 : scan hit5 (downCost.drop 7) 2 27915178 10345381 = false := by
  change scan hit5 (8049772 :: downCost.drop 8) 2 27915178 10345381 = false
  exact scan_reassemble hit5 8049772 (downCost.drop 8) 2 27915178 10345381
    (by decide) (by decide) checkDown5Part106 checkDown5Part107

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part109 : scan hit5 (downCost.drop 6) 3 35729014 2531545 = false := by
  change scan hit5 (7813836 :: downCost.drop 7) 3 35729014 2531545 = false
  exact scan_reassemble hit5 7813836 (downCost.drop 7) 3 35729014 2531545
    (by decide) (by decide) checkDown5Part95 checkDown5Part108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part110 : scan hit5 (downCost.drop 13) 2 28409555 9851004 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part111 : scan hit5 (downCost.drop 13) 1 17755818 20504741 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part112 : scan hit5 (downCost.drop 12) 2 28409555 9851004 = false := by
  change scan hit5 (10653737 :: downCost.drop 13) 2 28409555 9851004 = false
  exact scan_reassemble hit5 10653737 (downCost.drop 13) 2 28409555 9851004
    (by decide) (by decide) checkDown5Part110 checkDown5Part111

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part113 : scan hit5 (downCost.drop 12) 1 18055337 20205222 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part114 : scan hit5 (downCost.drop 11) 2 28409555 9851004 = false := by
  change scan hit5 (10354218 :: downCost.drop 12) 2 28409555 9851004 = false
  exact scan_reassemble hit5 10354218 (downCost.drop 12) 2 28409555 9851004
    (by decide) (by decide) checkDown5Part112 checkDown5Part113

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part115 : scan hit5 (downCost.drop 11) 1 18546790 19713769 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part116 : scan hit5 (downCost.drop 10) 2 28409555 9851004 = false := by
  change scan hit5 (9862765 :: downCost.drop 11) 2 28409555 9851004 = false
  exact scan_reassemble hit5 9862765 (downCost.drop 11) 2 28409555 9851004
    (by decide) (by decide) checkDown5Part114 checkDown5Part115

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part117 : scan hit5 (downCost.drop 10) 1 19092126 19168433 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part118 : scan hit5 (downCost.drop 9) 2 28409555 9851004 = false := by
  change scan hit5 (9317429 :: downCost.drop 10) 2 28409555 9851004 = false
  exact scan_reassemble hit5 9317429 (downCost.drop 10) 2 28409555 9851004
    (by decide) (by decide) checkDown5Part116 checkDown5Part117

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part119 : scan hit5 (downCost.drop 9) 1 19286532 18974027 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part120 : scan hit5 (downCost.drop 8) 2 28409555 9851004 = false := by
  change scan hit5 (9123023 :: downCost.drop 9) 2 28409555 9851004 = false
  exact scan_reassemble hit5 9123023 (downCost.drop 9) 2 28409555 9851004
    (by decide) (by decide) checkDown5Part118 checkDown5Part119

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part121 : scan hit5 (downCost.drop 8) 1 20359783 17900776 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part122 : scan hit5 (downCost.drop 7) 2 28409555 9851004 = false := by
  change scan hit5 (8049772 :: downCost.drop 8) 2 28409555 9851004 = false
  exact scan_reassemble hit5 8049772 (downCost.drop 8) 2 28409555 9851004
    (by decide) (by decide) checkDown5Part120 checkDown5Part121

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part123 : scan hit5 (downCost.drop 7) 1 20595719 17664840 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part124 : scan hit5 (downCost.drop 6) 2 28409555 9851004 = false := by
  change scan hit5 (7813836 :: downCost.drop 7) 2 28409555 9851004 = false
  exact scan_reassemble hit5 7813836 (downCost.drop 7) 2 28409555 9851004
    (by decide) (by decide) checkDown5Part122 checkDown5Part123

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part125 : scan hit5 (downCost.drop 5) 3 35729014 2531545 = false := by
  change scan hit5 (7319459 :: downCost.drop 6) 3 35729014 2531545 = false
  exact scan_reassemble hit5 7319459 (downCost.drop 6) 3 35729014 2531545
    (by decide) (by decide) checkDown5Part109 checkDown5Part124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part126 : scan hit5 (downCost.drop 13) 2 28668308 9592251 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part127 : scan hit5 (downCost.drop 13) 1 18014571 20245988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part128 : scan hit5 (downCost.drop 12) 2 28668308 9592251 = false := by
  change scan hit5 (10653737 :: downCost.drop 13) 2 28668308 9592251 = false
  exact scan_reassemble hit5 10653737 (downCost.drop 13) 2 28668308 9592251
    (by decide) (by decide) checkDown5Part126 checkDown5Part127

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part129 : scan hit5 (downCost.drop 12) 1 18314090 19946469 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part130 : scan hit5 (downCost.drop 11) 2 28668308 9592251 = false := by
  change scan hit5 (10354218 :: downCost.drop 12) 2 28668308 9592251 = false
  exact scan_reassemble hit5 10354218 (downCost.drop 12) 2 28668308 9592251
    (by decide) (by decide) checkDown5Part128 checkDown5Part129

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part131 : scan hit5 (downCost.drop 11) 1 18805543 19455016 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part132 : scan hit5 (downCost.drop 10) 2 28668308 9592251 = false := by
  change scan hit5 (9862765 :: downCost.drop 11) 2 28668308 9592251 = false
  exact scan_reassemble hit5 9862765 (downCost.drop 11) 2 28668308 9592251
    (by decide) (by decide) checkDown5Part130 checkDown5Part131

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part133 : scan hit5 (downCost.drop 10) 1 19350879 18909680 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part134 : scan hit5 (downCost.drop 9) 2 28668308 9592251 = false := by
  change scan hit5 (9317429 :: downCost.drop 10) 2 28668308 9592251 = false
  exact scan_reassemble hit5 9317429 (downCost.drop 10) 2 28668308 9592251
    (by decide) (by decide) checkDown5Part132 checkDown5Part133

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part135 : scan hit5 (downCost.drop 9) 1 19545285 18715274 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part136 : scan hit5 (downCost.drop 8) 2 28668308 9592251 = false := by
  change scan hit5 (9123023 :: downCost.drop 9) 2 28668308 9592251 = false
  exact scan_reassemble hit5 9123023 (downCost.drop 9) 2 28668308 9592251
    (by decide) (by decide) checkDown5Part134 checkDown5Part135

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part137 : scan hit5 (downCost.drop 8) 1 20618536 17642023 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part138 : scan hit5 (downCost.drop 7) 2 28668308 9592251 = false := by
  change scan hit5 (8049772 :: downCost.drop 8) 2 28668308 9592251 = false
  exact scan_reassemble hit5 8049772 (downCost.drop 8) 2 28668308 9592251
    (by decide) (by decide) checkDown5Part136 checkDown5Part137

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part139 : scan hit5 (downCost.drop 7) 1 20854472 17406087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part140 : scan hit5 (downCost.drop 6) 2 28668308 9592251 = false := by
  change scan hit5 (7813836 :: downCost.drop 7) 2 28668308 9592251 = false
  exact scan_reassemble hit5 7813836 (downCost.drop 7) 2 28668308 9592251
    (by decide) (by decide) checkDown5Part138 checkDown5Part139

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part141 : scan hit5 (downCost.drop 6) 1 21348849 16911710 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part142 : scan hit5 (downCost.drop 5) 2 28668308 9592251 = false := by
  change scan hit5 (7319459 :: downCost.drop 6) 2 28668308 9592251 = false
  exact scan_reassemble hit5 7319459 (downCost.drop 6) 2 28668308 9592251
    (by decide) (by decide) checkDown5Part140 checkDown5Part141

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part143 : scan hit5 (downCost.drop 4) 3 35729014 2531545 = false := by
  change scan hit5 (7060706 :: downCost.drop 5) 3 35729014 2531545 = false
  exact scan_reassemble hit5 7060706 (downCost.drop 5) 3 35729014 2531545
    (by decide) (by decide) checkDown5Part125 checkDown5Part142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part144 : scan hit5 (downCost.drop 13) 2 30392809 7867750 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part145 : scan hit5 (downCost.drop 13) 1 19739072 18521487 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part146 : scan hit5 (downCost.drop 12) 2 30392809 7867750 = false := by
  change scan hit5 (10653737 :: downCost.drop 13) 2 30392809 7867750 = false
  exact scan_reassemble hit5 10653737 (downCost.drop 13) 2 30392809 7867750
    (by decide) (by decide) checkDown5Part144 checkDown5Part145

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part147 : scan hit5 (downCost.drop 12) 1 20038591 18221968 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part148 : scan hit5 (downCost.drop 11) 2 30392809 7867750 = false := by
  change scan hit5 (10354218 :: downCost.drop 12) 2 30392809 7867750 = false
  exact scan_reassemble hit5 10354218 (downCost.drop 12) 2 30392809 7867750
    (by decide) (by decide) checkDown5Part146 checkDown5Part147

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part149 : scan hit5 (downCost.drop 11) 1 20530044 17730515 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part150 : scan hit5 (downCost.drop 10) 2 30392809 7867750 = false := by
  change scan hit5 (9862765 :: downCost.drop 11) 2 30392809 7867750 = false
  exact scan_reassemble hit5 9862765 (downCost.drop 11) 2 30392809 7867750
    (by decide) (by decide) checkDown5Part148 checkDown5Part149

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part151 : scan hit5 (downCost.drop 10) 1 21075380 17185179 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part152 : scan hit5 (downCost.drop 9) 2 30392809 7867750 = false := by
  change scan hit5 (9317429 :: downCost.drop 10) 2 30392809 7867750 = false
  exact scan_reassemble hit5 9317429 (downCost.drop 10) 2 30392809 7867750
    (by decide) (by decide) checkDown5Part150 checkDown5Part151

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part153 : scan hit5 (downCost.drop 9) 1 21269786 16990773 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part154 : scan hit5 (downCost.drop 8) 2 30392809 7867750 = false := by
  change scan hit5 (9123023 :: downCost.drop 9) 2 30392809 7867750 = false
  exact scan_reassemble hit5 9123023 (downCost.drop 9) 2 30392809 7867750
    (by decide) (by decide) checkDown5Part152 checkDown5Part153

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part155 : scan hit5 (downCost.drop 8) 1 22343037 15917522 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part156 : scan hit5 (downCost.drop 7) 2 30392809 7867750 = false := by
  change scan hit5 (8049772 :: downCost.drop 8) 2 30392809 7867750 = false
  exact scan_reassemble hit5 8049772 (downCost.drop 8) 2 30392809 7867750
    (by decide) (by decide) checkDown5Part154 checkDown5Part155

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part157 : scan hit5 (downCost.drop 7) 1 22578973 15681586 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part158 : scan hit5 (downCost.drop 6) 2 30392809 7867750 = false := by
  change scan hit5 (7813836 :: downCost.drop 7) 2 30392809 7867750 = false
  exact scan_reassemble hit5 7813836 (downCost.drop 7) 2 30392809 7867750
    (by decide) (by decide) checkDown5Part156 checkDown5Part157

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part159 : scan hit5 (downCost.drop 6) 1 23073350 15187209 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part160 : scan hit5 (downCost.drop 5) 2 30392809 7867750 = false := by
  change scan hit5 (7319459 :: downCost.drop 6) 2 30392809 7867750 = false
  exact scan_reassemble hit5 7319459 (downCost.drop 6) 2 30392809 7867750
    (by decide) (by decide) checkDown5Part158 checkDown5Part159

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part161 : scan hit5 (downCost.drop 5) 1 23332103 14928456 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part162 : scan hit5 (downCost.drop 4) 2 30392809 7867750 = false := by
  change scan hit5 (7060706 :: downCost.drop 5) 2 30392809 7867750 = false
  exact scan_reassemble hit5 7060706 (downCost.drop 5) 2 30392809 7867750
    (by decide) (by decide) checkDown5Part160 checkDown5Part161

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part163 : scan hit5 (downCost.drop 3) 3 35729014 2531545 = false := by
  change scan hit5 (5336205 :: downCost.drop 4) 3 35729014 2531545 = false
  exact scan_reassemble hit5 5336205 (downCost.drop 4) 3 35729014 2531545
    (by decide) (by decide) checkDown5Part143 checkDown5Part162

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part164 : scan hit5 (downCost.drop 13) 2 32438034 5822525 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part165 : scan hit5 (downCost.drop 13) 1 21784297 16476262 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part166 : scan hit5 (downCost.drop 12) 2 32438034 5822525 = false := by
  change scan hit5 (10653737 :: downCost.drop 13) 2 32438034 5822525 = false
  exact scan_reassemble hit5 10653737 (downCost.drop 13) 2 32438034 5822525
    (by decide) (by decide) checkDown5Part164 checkDown5Part165

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part167 : scan hit5 (downCost.drop 12) 1 22083816 16176743 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part168 : scan hit5 (downCost.drop 11) 2 32438034 5822525 = false := by
  change scan hit5 (10354218 :: downCost.drop 12) 2 32438034 5822525 = false
  exact scan_reassemble hit5 10354218 (downCost.drop 12) 2 32438034 5822525
    (by decide) (by decide) checkDown5Part166 checkDown5Part167

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part169 : scan hit5 (downCost.drop 11) 1 22575269 15685290 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part170 : scan hit5 (downCost.drop 10) 2 32438034 5822525 = false := by
  change scan hit5 (9862765 :: downCost.drop 11) 2 32438034 5822525 = false
  exact scan_reassemble hit5 9862765 (downCost.drop 11) 2 32438034 5822525
    (by decide) (by decide) checkDown5Part168 checkDown5Part169

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part171 : scan hit5 (downCost.drop 10) 1 23120605 15139954 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part172 : scan hit5 (downCost.drop 9) 2 32438034 5822525 = false := by
  change scan hit5 (9317429 :: downCost.drop 10) 2 32438034 5822525 = false
  exact scan_reassemble hit5 9317429 (downCost.drop 10) 2 32438034 5822525
    (by decide) (by decide) checkDown5Part170 checkDown5Part171

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part173 : scan hit5 (downCost.drop 9) 1 23315011 14945548 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part174 : scan hit5 (downCost.drop 8) 2 32438034 5822525 = false := by
  change scan hit5 (9123023 :: downCost.drop 9) 2 32438034 5822525 = false
  exact scan_reassemble hit5 9123023 (downCost.drop 9) 2 32438034 5822525
    (by decide) (by decide) checkDown5Part172 checkDown5Part173

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part175 : scan hit5 (downCost.drop 8) 1 24388262 13872297 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part176 : scan hit5 (downCost.drop 7) 2 32438034 5822525 = false := by
  change scan hit5 (8049772 :: downCost.drop 8) 2 32438034 5822525 = false
  exact scan_reassemble hit5 8049772 (downCost.drop 8) 2 32438034 5822525
    (by decide) (by decide) checkDown5Part174 checkDown5Part175

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part177 : scan hit5 (downCost.drop 7) 1 24624198 13636361 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part178 : scan hit5 (downCost.drop 6) 2 32438034 5822525 = false := by
  change scan hit5 (7813836 :: downCost.drop 7) 2 32438034 5822525 = false
  exact scan_reassemble hit5 7813836 (downCost.drop 7) 2 32438034 5822525
    (by decide) (by decide) checkDown5Part176 checkDown5Part177

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part179 : scan hit5 (downCost.drop 6) 1 25118575 13141984 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part180 : scan hit5 (downCost.drop 5) 2 32438034 5822525 = false := by
  change scan hit5 (7319459 :: downCost.drop 6) 2 32438034 5822525 = false
  exact scan_reassemble hit5 7319459 (downCost.drop 6) 2 32438034 5822525
    (by decide) (by decide) checkDown5Part178 checkDown5Part179

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part181 : scan hit5 (downCost.drop 5) 1 25377328 12883231 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part182 : scan hit5 (downCost.drop 4) 2 32438034 5822525 = false := by
  change scan hit5 (7060706 :: downCost.drop 5) 2 32438034 5822525 = false
  exact scan_reassemble hit5 7060706 (downCost.drop 5) 2 32438034 5822525
    (by decide) (by decide) checkDown5Part180 checkDown5Part181

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part183 : scan hit5 (downCost.drop 4) 1 27101829 11158730 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part184 : scan hit5 (downCost.drop 3) 2 32438034 5822525 = false := by
  change scan hit5 (5336205 :: downCost.drop 4) 2 32438034 5822525 = false
  exact scan_reassemble hit5 5336205 (downCost.drop 4) 2 32438034 5822525
    (by decide) (by decide) checkDown5Part182 checkDown5Part183

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part185 : scan hit5 (downCost.drop 2) 3 35729014 2531545 = false := by
  change scan hit5 (3290980 :: downCost.drop 3) 3 35729014 2531545 = false
  exact scan_reassemble hit5 3290980 (downCost.drop 3) 3 35729014 2531545
    (by decide) (by decide) checkDown5Part163 checkDown5Part184

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part186 : scan hit5 (downCost.drop 1) 4 38260559 0 = false := by
  change scan hit5 (2531545 :: downCost.drop 2) 4 38260559 0 = false
  exact scan_reassemble hit5 2531545 (downCost.drop 2) 4 38260559 0
    (by decide) (by decide) checkDown5Part78 checkDown5Part185

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part187 : scan hit5 (downCost.drop 11) 3 36124100 2136459 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part188 : scan hit5 (downCost.drop 11) 2 26261335 11999224 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part189 : scan hit5 (downCost.drop 10) 3 36124100 2136459 = false := by
  change scan hit5 (9862765 :: downCost.drop 11) 3 36124100 2136459 = false
  exact scan_reassemble hit5 9862765 (downCost.drop 11) 3 36124100 2136459
    (by decide) (by decide) checkDown5Part187 checkDown5Part188

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part190 : scan hit5 (downCost.drop 10) 2 26806671 11453888 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part191 : scan hit5 (downCost.drop 9) 3 36124100 2136459 = false := by
  change scan hit5 (9317429 :: downCost.drop 10) 3 36124100 2136459 = false
  exact scan_reassemble hit5 9317429 (downCost.drop 10) 3 36124100 2136459
    (by decide) (by decide) checkDown5Part189 checkDown5Part190

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part192 : scan hit5 (downCost.drop 9) 2 27001077 11259482 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part193 : scan hit5 (downCost.drop 8) 3 36124100 2136459 = false := by
  change scan hit5 (9123023 :: downCost.drop 9) 3 36124100 2136459 = false
  exact scan_reassemble hit5 9123023 (downCost.drop 9) 3 36124100 2136459
    (by decide) (by decide) checkDown5Part191 checkDown5Part192

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part194 : scan hit5 (downCost.drop 13) 2 28074328 10186231 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part195 : scan hit5 (downCost.drop 13) 1 17420591 20839968 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part196 : scan hit5 (downCost.drop 12) 2 28074328 10186231 = false := by
  change scan hit5 (10653737 :: downCost.drop 13) 2 28074328 10186231 = false
  exact scan_reassemble hit5 10653737 (downCost.drop 13) 2 28074328 10186231
    (by decide) (by decide) checkDown5Part194 checkDown5Part195

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part197 : scan hit5 (downCost.drop 12) 1 17720110 20540449 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part198 : scan hit5 (downCost.drop 11) 2 28074328 10186231 = false := by
  change scan hit5 (10354218 :: downCost.drop 12) 2 28074328 10186231 = false
  exact scan_reassemble hit5 10354218 (downCost.drop 12) 2 28074328 10186231
    (by decide) (by decide) checkDown5Part196 checkDown5Part197

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part199 : scan hit5 (downCost.drop 11) 1 18211563 20048996 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part200 : scan hit5 (downCost.drop 10) 2 28074328 10186231 = false := by
  change scan hit5 (9862765 :: downCost.drop 11) 2 28074328 10186231 = false
  exact scan_reassemble hit5 9862765 (downCost.drop 11) 2 28074328 10186231
    (by decide) (by decide) checkDown5Part198 checkDown5Part199

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part201 : scan hit5 (downCost.drop 10) 1 18756899 19503660 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part202 : scan hit5 (downCost.drop 9) 2 28074328 10186231 = false := by
  change scan hit5 (9317429 :: downCost.drop 10) 2 28074328 10186231 = false
  exact scan_reassemble hit5 9317429 (downCost.drop 10) 2 28074328 10186231
    (by decide) (by decide) checkDown5Part200 checkDown5Part201

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part203 : scan hit5 (downCost.drop 9) 1 18951305 19309254 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part204 : scan hit5 (downCost.drop 8) 2 28074328 10186231 = false := by
  change scan hit5 (9123023 :: downCost.drop 9) 2 28074328 10186231 = false
  exact scan_reassemble hit5 9123023 (downCost.drop 9) 2 28074328 10186231
    (by decide) (by decide) checkDown5Part202 checkDown5Part203

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part205 : scan hit5 (downCost.drop 7) 3 36124100 2136459 = false := by
  change scan hit5 (8049772 :: downCost.drop 8) 3 36124100 2136459 = false
  exact scan_reassemble hit5 8049772 (downCost.drop 8) 3 36124100 2136459
    (by decide) (by decide) checkDown5Part193 checkDown5Part204

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part206 : scan hit5 (downCost.drop 13) 2 28310264 9950295 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part207 : scan hit5 (downCost.drop 13) 1 17656527 20604032 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part208 : scan hit5 (downCost.drop 12) 2 28310264 9950295 = false := by
  change scan hit5 (10653737 :: downCost.drop 13) 2 28310264 9950295 = false
  exact scan_reassemble hit5 10653737 (downCost.drop 13) 2 28310264 9950295
    (by decide) (by decide) checkDown5Part206 checkDown5Part207

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part209 : scan hit5 (downCost.drop 12) 1 17956046 20304513 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part210 : scan hit5 (downCost.drop 11) 2 28310264 9950295 = false := by
  change scan hit5 (10354218 :: downCost.drop 12) 2 28310264 9950295 = false
  exact scan_reassemble hit5 10354218 (downCost.drop 12) 2 28310264 9950295
    (by decide) (by decide) checkDown5Part208 checkDown5Part209

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part211 : scan hit5 (downCost.drop 11) 1 18447499 19813060 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part212 : scan hit5 (downCost.drop 10) 2 28310264 9950295 = false := by
  change scan hit5 (9862765 :: downCost.drop 11) 2 28310264 9950295 = false
  exact scan_reassemble hit5 9862765 (downCost.drop 11) 2 28310264 9950295
    (by decide) (by decide) checkDown5Part210 checkDown5Part211

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part213 : scan hit5 (downCost.drop 10) 1 18992835 19267724 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part214 : scan hit5 (downCost.drop 9) 2 28310264 9950295 = false := by
  change scan hit5 (9317429 :: downCost.drop 10) 2 28310264 9950295 = false
  exact scan_reassemble hit5 9317429 (downCost.drop 10) 2 28310264 9950295
    (by decide) (by decide) checkDown5Part212 checkDown5Part213

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part215 : scan hit5 (downCost.drop 9) 1 19187241 19073318 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part216 : scan hit5 (downCost.drop 8) 2 28310264 9950295 = false := by
  change scan hit5 (9123023 :: downCost.drop 9) 2 28310264 9950295 = false
  exact scan_reassemble hit5 9123023 (downCost.drop 9) 2 28310264 9950295
    (by decide) (by decide) checkDown5Part214 checkDown5Part215

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part217 : scan hit5 (downCost.drop 8) 1 20260492 18000067 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part218 : scan hit5 (downCost.drop 7) 2 28310264 9950295 = false := by
  change scan hit5 (8049772 :: downCost.drop 8) 2 28310264 9950295 = false
  exact scan_reassemble hit5 8049772 (downCost.drop 8) 2 28310264 9950295
    (by decide) (by decide) checkDown5Part216 checkDown5Part217

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part219 : scan hit5 (downCost.drop 6) 3 36124100 2136459 = false := by
  change scan hit5 (7813836 :: downCost.drop 7) 3 36124100 2136459 = false
  exact scan_reassemble hit5 7813836 (downCost.drop 7) 3 36124100 2136459
    (by decide) (by decide) checkDown5Part205 checkDown5Part218

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part220 : scan hit5 (downCost.drop 13) 2 28804641 9455918 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part221 : scan hit5 (downCost.drop 13) 1 18150904 20109655 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part222 : scan hit5 (downCost.drop 12) 2 28804641 9455918 = false := by
  change scan hit5 (10653737 :: downCost.drop 13) 2 28804641 9455918 = false
  exact scan_reassemble hit5 10653737 (downCost.drop 13) 2 28804641 9455918
    (by decide) (by decide) checkDown5Part220 checkDown5Part221

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part223 : scan hit5 (downCost.drop 12) 1 18450423 19810136 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part224 : scan hit5 (downCost.drop 11) 2 28804641 9455918 = false := by
  change scan hit5 (10354218 :: downCost.drop 12) 2 28804641 9455918 = false
  exact scan_reassemble hit5 10354218 (downCost.drop 12) 2 28804641 9455918
    (by decide) (by decide) checkDown5Part222 checkDown5Part223

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part225 : scan hit5 (downCost.drop 11) 1 18941876 19318683 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part226 : scan hit5 (downCost.drop 10) 2 28804641 9455918 = false := by
  change scan hit5 (9862765 :: downCost.drop 11) 2 28804641 9455918 = false
  exact scan_reassemble hit5 9862765 (downCost.drop 11) 2 28804641 9455918
    (by decide) (by decide) checkDown5Part224 checkDown5Part225

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part227 : scan hit5 (downCost.drop 10) 1 19487212 18773347 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part228 : scan hit5 (downCost.drop 9) 2 28804641 9455918 = false := by
  change scan hit5 (9317429 :: downCost.drop 10) 2 28804641 9455918 = false
  exact scan_reassemble hit5 9317429 (downCost.drop 10) 2 28804641 9455918
    (by decide) (by decide) checkDown5Part226 checkDown5Part227

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part229 : scan hit5 (downCost.drop 9) 1 19681618 18578941 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part230 : scan hit5 (downCost.drop 8) 2 28804641 9455918 = false := by
  change scan hit5 (9123023 :: downCost.drop 9) 2 28804641 9455918 = false
  exact scan_reassemble hit5 9123023 (downCost.drop 9) 2 28804641 9455918
    (by decide) (by decide) checkDown5Part228 checkDown5Part229

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part231 : scan hit5 (downCost.drop 8) 1 20754869 17505690 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part232 : scan hit5 (downCost.drop 7) 2 28804641 9455918 = false := by
  change scan hit5 (8049772 :: downCost.drop 8) 2 28804641 9455918 = false
  exact scan_reassemble hit5 8049772 (downCost.drop 8) 2 28804641 9455918
    (by decide) (by decide) checkDown5Part230 checkDown5Part231

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part233 : scan hit5 (downCost.drop 7) 1 20990805 17269754 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part234 : scan hit5 (downCost.drop 6) 2 28804641 9455918 = false := by
  change scan hit5 (7813836 :: downCost.drop 7) 2 28804641 9455918 = false
  exact scan_reassemble hit5 7813836 (downCost.drop 7) 2 28804641 9455918
    (by decide) (by decide) checkDown5Part232 checkDown5Part233

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part235 : scan hit5 (downCost.drop 5) 3 36124100 2136459 = false := by
  change scan hit5 (7319459 :: downCost.drop 6) 3 36124100 2136459 = false
  exact scan_reassemble hit5 7319459 (downCost.drop 6) 3 36124100 2136459
    (by decide) (by decide) checkDown5Part219 checkDown5Part234

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part236 : scan hit5 (downCost.drop 13) 2 29063394 9197165 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part237 : scan hit5 (downCost.drop 13) 1 18409657 19850902 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part238 : scan hit5 (downCost.drop 12) 2 29063394 9197165 = false := by
  change scan hit5 (10653737 :: downCost.drop 13) 2 29063394 9197165 = false
  exact scan_reassemble hit5 10653737 (downCost.drop 13) 2 29063394 9197165
    (by decide) (by decide) checkDown5Part236 checkDown5Part237

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part239 : scan hit5 (downCost.drop 12) 1 18709176 19551383 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part240 : scan hit5 (downCost.drop 11) 2 29063394 9197165 = false := by
  change scan hit5 (10354218 :: downCost.drop 12) 2 29063394 9197165 = false
  exact scan_reassemble hit5 10354218 (downCost.drop 12) 2 29063394 9197165
    (by decide) (by decide) checkDown5Part238 checkDown5Part239

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part241 : scan hit5 (downCost.drop 11) 1 19200629 19059930 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part242 : scan hit5 (downCost.drop 10) 2 29063394 9197165 = false := by
  change scan hit5 (9862765 :: downCost.drop 11) 2 29063394 9197165 = false
  exact scan_reassemble hit5 9862765 (downCost.drop 11) 2 29063394 9197165
    (by decide) (by decide) checkDown5Part240 checkDown5Part241

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part243 : scan hit5 (downCost.drop 10) 1 19745965 18514594 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part244 : scan hit5 (downCost.drop 9) 2 29063394 9197165 = false := by
  change scan hit5 (9317429 :: downCost.drop 10) 2 29063394 9197165 = false
  exact scan_reassemble hit5 9317429 (downCost.drop 10) 2 29063394 9197165
    (by decide) (by decide) checkDown5Part242 checkDown5Part243

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part245 : scan hit5 (downCost.drop 9) 1 19940371 18320188 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part246 : scan hit5 (downCost.drop 8) 2 29063394 9197165 = false := by
  change scan hit5 (9123023 :: downCost.drop 9) 2 29063394 9197165 = false
  exact scan_reassemble hit5 9123023 (downCost.drop 9) 2 29063394 9197165
    (by decide) (by decide) checkDown5Part244 checkDown5Part245

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part247 : scan hit5 (downCost.drop 8) 1 21013622 17246937 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part248 : scan hit5 (downCost.drop 7) 2 29063394 9197165 = false := by
  change scan hit5 (8049772 :: downCost.drop 8) 2 29063394 9197165 = false
  exact scan_reassemble hit5 8049772 (downCost.drop 8) 2 29063394 9197165
    (by decide) (by decide) checkDown5Part246 checkDown5Part247

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part249 : scan hit5 (downCost.drop 7) 1 21249558 17011001 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part250 : scan hit5 (downCost.drop 6) 2 29063394 9197165 = false := by
  change scan hit5 (7813836 :: downCost.drop 7) 2 29063394 9197165 = false
  exact scan_reassemble hit5 7813836 (downCost.drop 7) 2 29063394 9197165
    (by decide) (by decide) checkDown5Part248 checkDown5Part249

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part251 : scan hit5 (downCost.drop 6) 1 21743935 16516624 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part252 : scan hit5 (downCost.drop 5) 2 29063394 9197165 = false := by
  change scan hit5 (7319459 :: downCost.drop 6) 2 29063394 9197165 = false
  exact scan_reassemble hit5 7319459 (downCost.drop 6) 2 29063394 9197165
    (by decide) (by decide) checkDown5Part250 checkDown5Part251

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part253 : scan hit5 (downCost.drop 4) 3 36124100 2136459 = false := by
  change scan hit5 (7060706 :: downCost.drop 5) 3 36124100 2136459 = false
  exact scan_reassemble hit5 7060706 (downCost.drop 5) 3 36124100 2136459
    (by decide) (by decide) checkDown5Part235 checkDown5Part252

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part254 : scan hit5 (downCost.drop 13) 2 30787895 7472664 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part255 : scan hit5 (downCost.drop 13) 1 20134158 18126401 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part256 : scan hit5 (downCost.drop 12) 2 30787895 7472664 = false := by
  change scan hit5 (10653737 :: downCost.drop 13) 2 30787895 7472664 = false
  exact scan_reassemble hit5 10653737 (downCost.drop 13) 2 30787895 7472664
    (by decide) (by decide) checkDown5Part254 checkDown5Part255

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part257 : scan hit5 (downCost.drop 12) 1 20433677 17826882 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part258 : scan hit5 (downCost.drop 11) 2 30787895 7472664 = false := by
  change scan hit5 (10354218 :: downCost.drop 12) 2 30787895 7472664 = false
  exact scan_reassemble hit5 10354218 (downCost.drop 12) 2 30787895 7472664
    (by decide) (by decide) checkDown5Part256 checkDown5Part257

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part259 : scan hit5 (downCost.drop 11) 1 20925130 17335429 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part260 : scan hit5 (downCost.drop 10) 2 30787895 7472664 = false := by
  change scan hit5 (9862765 :: downCost.drop 11) 2 30787895 7472664 = false
  exact scan_reassemble hit5 9862765 (downCost.drop 11) 2 30787895 7472664
    (by decide) (by decide) checkDown5Part258 checkDown5Part259

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part261 : scan hit5 (downCost.drop 10) 1 21470466 16790093 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part262 : scan hit5 (downCost.drop 9) 2 30787895 7472664 = false := by
  change scan hit5 (9317429 :: downCost.drop 10) 2 30787895 7472664 = false
  exact scan_reassemble hit5 9317429 (downCost.drop 10) 2 30787895 7472664
    (by decide) (by decide) checkDown5Part260 checkDown5Part261

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part263 : scan hit5 (downCost.drop 9) 1 21664872 16595687 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part264 : scan hit5 (downCost.drop 8) 2 30787895 7472664 = false := by
  change scan hit5 (9123023 :: downCost.drop 9) 2 30787895 7472664 = false
  exact scan_reassemble hit5 9123023 (downCost.drop 9) 2 30787895 7472664
    (by decide) (by decide) checkDown5Part262 checkDown5Part263

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part265 : scan hit5 (downCost.drop 8) 1 22738123 15522436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part266 : scan hit5 (downCost.drop 7) 2 30787895 7472664 = false := by
  change scan hit5 (8049772 :: downCost.drop 8) 2 30787895 7472664 = false
  exact scan_reassemble hit5 8049772 (downCost.drop 8) 2 30787895 7472664
    (by decide) (by decide) checkDown5Part264 checkDown5Part265

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part267 : scan hit5 (downCost.drop 7) 1 22974059 15286500 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part268 : scan hit5 (downCost.drop 6) 2 30787895 7472664 = false := by
  change scan hit5 (7813836 :: downCost.drop 7) 2 30787895 7472664 = false
  exact scan_reassemble hit5 7813836 (downCost.drop 7) 2 30787895 7472664
    (by decide) (by decide) checkDown5Part266 checkDown5Part267

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part269 : scan hit5 (downCost.drop 6) 1 23468436 14792123 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part270 : scan hit5 (downCost.drop 5) 2 30787895 7472664 = false := by
  change scan hit5 (7319459 :: downCost.drop 6) 2 30787895 7472664 = false
  exact scan_reassemble hit5 7319459 (downCost.drop 6) 2 30787895 7472664
    (by decide) (by decide) checkDown5Part268 checkDown5Part269

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part271 : scan hit5 (downCost.drop 5) 1 23727189 14533370 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part272 : scan hit5 (downCost.drop 4) 2 30787895 7472664 = false := by
  change scan hit5 (7060706 :: downCost.drop 5) 2 30787895 7472664 = false
  exact scan_reassemble hit5 7060706 (downCost.drop 5) 2 30787895 7472664
    (by decide) (by decide) checkDown5Part270 checkDown5Part271

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part273 : scan hit5 (downCost.drop 3) 3 36124100 2136459 = false := by
  change scan hit5 (5336205 :: downCost.drop 4) 3 36124100 2136459 = false
  exact scan_reassemble hit5 5336205 (downCost.drop 4) 3 36124100 2136459
    (by decide) (by decide) checkDown5Part253 checkDown5Part272

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part274 : scan hit5 (downCost.drop 13) 2 32833120 5427439 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part275 : scan hit5 (downCost.drop 13) 1 22179383 16081176 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part276 : scan hit5 (downCost.drop 12) 2 32833120 5427439 = false := by
  change scan hit5 (10653737 :: downCost.drop 13) 2 32833120 5427439 = false
  exact scan_reassemble hit5 10653737 (downCost.drop 13) 2 32833120 5427439
    (by decide) (by decide) checkDown5Part274 checkDown5Part275

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part277 : scan hit5 (downCost.drop 12) 1 22478902 15781657 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part278 : scan hit5 (downCost.drop 11) 2 32833120 5427439 = false := by
  change scan hit5 (10354218 :: downCost.drop 12) 2 32833120 5427439 = false
  exact scan_reassemble hit5 10354218 (downCost.drop 12) 2 32833120 5427439
    (by decide) (by decide) checkDown5Part276 checkDown5Part277

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part279 : scan hit5 (downCost.drop 11) 1 22970355 15290204 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part280 : scan hit5 (downCost.drop 10) 2 32833120 5427439 = false := by
  change scan hit5 (9862765 :: downCost.drop 11) 2 32833120 5427439 = false
  exact scan_reassemble hit5 9862765 (downCost.drop 11) 2 32833120 5427439
    (by decide) (by decide) checkDown5Part278 checkDown5Part279

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part281 : scan hit5 (downCost.drop 10) 1 23515691 14744868 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part282 : scan hit5 (downCost.drop 9) 2 32833120 5427439 = false := by
  change scan hit5 (9317429 :: downCost.drop 10) 2 32833120 5427439 = false
  exact scan_reassemble hit5 9317429 (downCost.drop 10) 2 32833120 5427439
    (by decide) (by decide) checkDown5Part280 checkDown5Part281

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part283 : scan hit5 (downCost.drop 9) 1 23710097 14550462 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part284 : scan hit5 (downCost.drop 8) 2 32833120 5427439 = false := by
  change scan hit5 (9123023 :: downCost.drop 9) 2 32833120 5427439 = false
  exact scan_reassemble hit5 9123023 (downCost.drop 9) 2 32833120 5427439
    (by decide) (by decide) checkDown5Part282 checkDown5Part283

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part285 : scan hit5 (downCost.drop 8) 1 24783348 13477211 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part286 : scan hit5 (downCost.drop 7) 2 32833120 5427439 = false := by
  change scan hit5 (8049772 :: downCost.drop 8) 2 32833120 5427439 = false
  exact scan_reassemble hit5 8049772 (downCost.drop 8) 2 32833120 5427439
    (by decide) (by decide) checkDown5Part284 checkDown5Part285

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part287 : scan hit5 (downCost.drop 7) 1 25019284 13241275 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part288 : scan hit5 (downCost.drop 6) 2 32833120 5427439 = false := by
  change scan hit5 (7813836 :: downCost.drop 7) 2 32833120 5427439 = false
  exact scan_reassemble hit5 7813836 (downCost.drop 7) 2 32833120 5427439
    (by decide) (by decide) checkDown5Part286 checkDown5Part287

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part289 : scan hit5 (downCost.drop 6) 1 25513661 12746898 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part290 : scan hit5 (downCost.drop 5) 2 32833120 5427439 = false := by
  change scan hit5 (7319459 :: downCost.drop 6) 2 32833120 5427439 = false
  exact scan_reassemble hit5 7319459 (downCost.drop 6) 2 32833120 5427439
    (by decide) (by decide) checkDown5Part288 checkDown5Part289

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part291 : scan hit5 (downCost.drop 5) 1 25772414 12488145 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part292 : scan hit5 (downCost.drop 4) 2 32833120 5427439 = false := by
  change scan hit5 (7060706 :: downCost.drop 5) 2 32833120 5427439 = false
  exact scan_reassemble hit5 7060706 (downCost.drop 5) 2 32833120 5427439
    (by decide) (by decide) checkDown5Part290 checkDown5Part291

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part293 : scan hit5 (downCost.drop 4) 1 27496915 10763644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part294 : scan hit5 (downCost.drop 3) 2 32833120 5427439 = false := by
  change scan hit5 (5336205 :: downCost.drop 4) 2 32833120 5427439 = false
  exact scan_reassemble hit5 5336205 (downCost.drop 4) 2 32833120 5427439
    (by decide) (by decide) checkDown5Part292 checkDown5Part293

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part295 : scan hit5 (downCost.drop 2) 3 36124100 2136459 = false := by
  change scan hit5 (3290980 :: downCost.drop 3) 3 36124100 2136459 = false
  exact scan_reassemble hit5 3290980 (downCost.drop 3) 3 36124100 2136459
    (by decide) (by decide) checkDown5Part273 checkDown5Part294

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part296 : scan hit5 (downCost.drop 13) 2 33592555 4668004 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part297 : scan hit5 (downCost.drop 13) 1 22938818 15321741 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part298 : scan hit5 (downCost.drop 12) 2 33592555 4668004 = false := by
  change scan hit5 (10653737 :: downCost.drop 13) 2 33592555 4668004 = false
  exact scan_reassemble hit5 10653737 (downCost.drop 13) 2 33592555 4668004
    (by decide) (by decide) checkDown5Part296 checkDown5Part297

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part299 : scan hit5 (downCost.drop 12) 1 23238337 15022222 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part300 : scan hit5 (downCost.drop 11) 2 33592555 4668004 = false := by
  change scan hit5 (10354218 :: downCost.drop 12) 2 33592555 4668004 = false
  exact scan_reassemble hit5 10354218 (downCost.drop 12) 2 33592555 4668004
    (by decide) (by decide) checkDown5Part298 checkDown5Part299

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part301 : scan hit5 (downCost.drop 11) 1 23729790 14530769 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part302 : scan hit5 (downCost.drop 10) 2 33592555 4668004 = false := by
  change scan hit5 (9862765 :: downCost.drop 11) 2 33592555 4668004 = false
  exact scan_reassemble hit5 9862765 (downCost.drop 11) 2 33592555 4668004
    (by decide) (by decide) checkDown5Part300 checkDown5Part301

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part303 : scan hit5 (downCost.drop 10) 1 24275126 13985433 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part304 : scan hit5 (downCost.drop 9) 2 33592555 4668004 = false := by
  change scan hit5 (9317429 :: downCost.drop 10) 2 33592555 4668004 = false
  exact scan_reassemble hit5 9317429 (downCost.drop 10) 2 33592555 4668004
    (by decide) (by decide) checkDown5Part302 checkDown5Part303

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part305 : scan hit5 (downCost.drop 9) 1 24469532 13791027 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part306 : scan hit5 (downCost.drop 8) 2 33592555 4668004 = false := by
  change scan hit5 (9123023 :: downCost.drop 9) 2 33592555 4668004 = false
  exact scan_reassemble hit5 9123023 (downCost.drop 9) 2 33592555 4668004
    (by decide) (by decide) checkDown5Part304 checkDown5Part305

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part307 : scan hit5 (downCost.drop 8) 1 25542783 12717776 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part308 : scan hit5 (downCost.drop 7) 2 33592555 4668004 = false := by
  change scan hit5 (8049772 :: downCost.drop 8) 2 33592555 4668004 = false
  exact scan_reassemble hit5 8049772 (downCost.drop 8) 2 33592555 4668004
    (by decide) (by decide) checkDown5Part306 checkDown5Part307

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part309 : scan hit5 (downCost.drop 7) 1 25778719 12481840 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part310 : scan hit5 (downCost.drop 6) 2 33592555 4668004 = false := by
  change scan hit5 (7813836 :: downCost.drop 7) 2 33592555 4668004 = false
  exact scan_reassemble hit5 7813836 (downCost.drop 7) 2 33592555 4668004
    (by decide) (by decide) checkDown5Part308 checkDown5Part309

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part311 : scan hit5 (downCost.drop 6) 1 26273096 11987463 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part312 : scan hit5 (downCost.drop 5) 2 33592555 4668004 = false := by
  change scan hit5 (7319459 :: downCost.drop 6) 2 33592555 4668004 = false
  exact scan_reassemble hit5 7319459 (downCost.drop 6) 2 33592555 4668004
    (by decide) (by decide) checkDown5Part310 checkDown5Part311

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part313 : scan hit5 (downCost.drop 5) 1 26531849 11728710 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part314 : scan hit5 (downCost.drop 4) 2 33592555 4668004 = false := by
  change scan hit5 (7060706 :: downCost.drop 5) 2 33592555 4668004 = false
  exact scan_reassemble hit5 7060706 (downCost.drop 5) 2 33592555 4668004
    (by decide) (by decide) checkDown5Part312 checkDown5Part313

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part315 : scan hit5 (downCost.drop 4) 1 28256350 10004209 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part316 : scan hit5 (downCost.drop 3) 2 33592555 4668004 = false := by
  change scan hit5 (5336205 :: downCost.drop 4) 2 33592555 4668004 = false
  exact scan_reassemble hit5 5336205 (downCost.drop 4) 2 33592555 4668004
    (by decide) (by decide) checkDown5Part314 checkDown5Part315

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part317 : scan hit5 (downCost.drop 3) 1 30301575 7958984 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part318 : scan hit5 (downCost.drop 2) 2 33592555 4668004 = false := by
  change scan hit5 (3290980 :: downCost.drop 3) 2 33592555 4668004 = false
  exact scan_reassemble hit5 3290980 (downCost.drop 3) 2 33592555 4668004
    (by decide) (by decide) checkDown5Part316 checkDown5Part317

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part319 : scan hit5 (downCost.drop 1) 3 36124100 2136459 = false := by
  change scan hit5 (2531545 :: downCost.drop 2) 3 36124100 2136459 = false
  exact scan_reassemble hit5 2531545 (downCost.drop 2) 3 36124100 2136459
    (by decide) (by decide) checkDown5Part295 checkDown5Part318

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5 : scan hit5 (downCost.drop 0) 4 38260559 0 = false := by
  change scan hit5 (2136459 :: downCost.drop 1) 4 38260559 0 = false
  exact scan_reassemble hit5 2136459 (downCost.drop 1) 4 38260559 0
    (by decide) (by decide) checkDown5Part186 checkDown5Part319

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=4) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    q ≠ 127380088 + (∑ i ∈ x,i) + (∑ i ∈ y,i) := by
  apply excludes 127380088 60808145 4 5 13295189 22547586
      downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([2136459,2531545,3290980,5336205] : List ℕ).toFinset downCost.toFinset 4 5336205 13295189
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([460808,2942989,4581924,6339758,8222107] : List ℕ).toFinset upCost.toFinset 5 8222107 22547586
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact checkUp5
  · simpa only [List.drop_zero] using checkDown5
  · exact hx
  · exact hy
  · exact cx
  · exact cy
  · exact hq

private def hit6 (q : ℕ) : Bool := (if q < 22935382 then (if q < 21147050 then (if q < 20833270 then (if q < 20533775 then (q == 20490941) else (if q < 20625201 then (q == 20533775) else (q == 20625201))) else (if q < 20878053 then (q == 20833270) else (if q < 20968207 then (q == 20878053) else (q == 20968207)))) else (if q < 21580805 then (if q < 21281310 then (q == 21147050) else (if q < 21389787 then (q == 21281310) else (q == 21389787))) else (if q < 22416124 then (q == 21580805) else (if q < 22591104 then (q == 22416124) else (q == 22591104))))) else (if q < 25129562 then (if q < 23338639 then (if q < 23028722 then (q == 22935382) else (if q < 23163659 then (q == 23028722) else (q == 23163659))) else (if q < 24473453 then (q == 23338639) else (if q < 24786556 then (q == 24473453) else (q == 24786556)))) else (if q < 26668905 then (if q < 25220988 then (q == 25129562) else (if q < 25877097 then (q == 25220988) else (q == 25877097))) else (if q < 27325014 then (q == 26668905) else (if q < 29382343 then (q == 27325014) else (q == 29382343))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkUp6 : scan (rejectedDemand queries 127380088 20355895 hit6) upCost 6 40452250 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown6 : scan hit6 (downCost.drop 0) 5 29382343 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem row6 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=5) (cy : y.card=6) {q : ℕ} (hq : q∈queries) :
    q ≠ 127380088 + (∑ i ∈ x,i) + (∑ i ∈ y,i) := by
  apply excludes 127380088 60808145 5 6 20355895 31425802
      downCost upCost queries hit6 downOrder upOrder qBound
  · exact floor ([2136459,2531545,3290980,5336205,7060706] : List ℕ).toFinset downCost.toFinset 5 7060706 20355895
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([460808,2942989,4581924,6339758,8222107,8878216] : List ℕ).toFinset upCost.toFinset 6 8878216 31425802
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact checkUp6
  · simpa only [List.drop_zero] using checkDown6
  · exact hx
  · exact hy
  · exact cx
  · exact cy
  · exact hq

theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H2 := by
  intro q hq x y hx hy same part
  have cases : y.card=5 ∨ y.card=6 := by omega
  rcases cases with c5 | c6
  · exact row5 x y hx hy (by omega) c5 hq
  · exact row6 x y hx hy (by omega) c6 hq
end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H2 := SparseExchangePoints.answer
