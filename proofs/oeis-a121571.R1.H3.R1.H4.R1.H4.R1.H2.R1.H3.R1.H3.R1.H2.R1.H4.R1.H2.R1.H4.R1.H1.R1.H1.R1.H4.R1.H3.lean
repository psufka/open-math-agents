import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private theorem qBound : ∀ q ∈ queries, q ≤ 247939684+99081799 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 40223129 then (if q < 35750222 then (if q < 34185451 then (if q < 33419466 then (if q < 32984264 then (if q < 32808763 then (if q < 32718833 then (q == 32651123) else (if q < 32737534 then (q == 32718833) else (q == 32737534))) else (if q < 32947294 then (if q < 32829833 then (q == 32808763) else (q == 32829833)) else (if q < 32967998 then (q == 32947294) else (q == 32967998)))) else (if q < 33135194 then (if q < 33033384 then (q == 32984264) else (if q < 33061553 then (q == 33033384) else (q == 33061553))) else (if q < 33295627 then (if q < 33173063 then (q == 33135194) else (q == 33173063)) else (if q < 33400625 then (q == 33295627) else (q == 33400625))))) else (if q < 33731156 then (if q < 33577368 then (if q < 33465725 then (q == 33419466) else (if q < 33468335 then (q == 33465725) else (q == 33468335))) else (if q < 33666413 then (if q < 33579978 then (q == 33577368) else (q == 33579978)) else (if q < 33715533 then (q == 33666413) else (q == 33715533)))) else (if q < 33919699 then (if q < 33811896 then (if q < 33731799 then (q == 33731156) else (q == 33731799)) else (if q < 33833609 then (q == 33811896) else (q == 33833609))) else (if q < 34148160 then (if q < 33920598 then (q == 33919699) else (q == 33920598)) else (if q < 34166750 then (q == 34148160) else (q == 34166750)))))) else (if q < 34932087 then (if q < 34478691 then (if q < 34294768 then (if q < 34215870 then (q == 34185451) else (if q < 34244039 then (q == 34215870) else (q == 34244039))) else (if q < 34413948 then (if q < 34302305 then (q == 34294768) else (q == 34302305)) else (if q < 34478113 then (q == 34413948) else (q == 34478113)))) else (if q < 34743544 then (if q < 34583111 then (if q < 34481301 then (q == 34478691) else (q == 34481301)) else (if q < 34734932 then (q == 34583111) else (q == 34734932))) else (if q < 34913642 then (if q < 34824284 then (q == 34743544) else (q == 34824284)) else (if q < 34914285 then (q == 34913642) else (q == 34914285))))) else (if q < 35330646 then (if q < 35102185 then (if q < 34932986 then (q == 34932087) else (if q < 34934989 then (q == 34932986) else (q == 34934989))) else (if q < 35262618 then (if q < 35163450 then (q == 35102185) else (q == 35163450)) else (if q < 35314693 then (q == 35262618) else (q == 35314693)))) else (if q < 35661177 then (if q < 35386457 then (if q < 35367616 then (q == 35330646) else (q == 35367616)) else (if q < 35491079 then (q == 35386457) else (q == 35491079))) else (if q < 35682524 then (if q < 35663787 then (q == 35661177) else (q == 35663787)) else (if q < 35747320 then (q == 35682524) else (q == 35747320))))))) else (if q < 37559880 then (if q < 36694912 then (if q < 36115151 then (if q < 35944550 then (if q < 35917418 then (q == 35750222) else (if q < 35926030 then (q == 35917418) else (q == 35926030))) else (if q < 35947377 then (if q < 35944767 then (q == 35944550) else (q == 35944767)) else (if q < 36114573 then (q == 35947377) else (q == 36114573)))) else (if q < 36445104 then (if q < 36377394 then (q == 36115151) else (if q < 36380004 then (q == 36377394) else (q == 36380004))) else (if q < 36550102 then (if q < 36497757 then (q == 36445104) else (q == 36497757)) else (if q < 36673565 then (q == 36550102) else (q == 36673565))))) else (if q < 37127539 then (if q < 36791275 then (if q < 36710535 then (q == 36694912) else (if q < 36762610 then (q == 36710535) else (q == 36762610))) else (if q < 37015896 then (if q < 36929806 then (q == 36791275) else (q == 36929806)) else (if q < 37127036 then (q == 37015896) else (q == 37127036)))) else (if q < 37349368 then (if q < 37281684 then (if q < 37130441 then (q == 37127539) else (q == 37130441)) else (if q < 37297637 then (q == 37281684) else (q == 37297637))) else (if q < 37458070 then (if q < 37392684 then (q == 37349368) else (q == 37392684)) else (if q < 37510145 then (q == 37458070) else (q == 37510145)))))) else (if q < 38640556 then (if q < 38140219 then (if q < 37714311 then (if q < 37562490 then (q == 37559880) else (if q < 37698045 then (q == 37562490) else (q == 37698045))) else (if q < 38028576 then (if q < 37893021 then (q == 37714311) else (q == 37893021)) else (if q < 38031186 then (q == 38028576) else (q == 38031186)))) else (if q < 38396460 then (if q < 38198382 then (if q < 38142829 then (q == 38140219) else (q == 38142829)) else (if q < 38310025 then (q == 38198382) else (q == 38310025))) else (if q < 38463813 then (if q < 38461203 then (q == 38396460) else (q == 38461203)) else (if q < 38531854 then (q == 38463813) else (q == 38531854))))) else (if q < 39211348 then (if q < 38806890 then (if q < 38729601 then (q == 38640556) else (if q < 38778721 then (q == 38729601) else (q == 38778721))) else (if q < 39040964 then (if q < 38896797 then (q == 38806890) else (q == 38896797)) else (if q < 39145962 then (q == 39040964) else (q == 39145962)))) else (if q < 39643689 then (if q < 39476493 then (if q < 39473591 then (q == 39211348) else (q == 39473591)) else (if q < 39477136 then (q == 39476493) else (q == 39477136))) else (if q < 39665036 then (if q < 39646299 then (q == 39643689) else (q == 39646299)) else (if q < 39893497 then (q == 39665036) else (q == 39893497)))))))) else (if q < 46980854 then (if q < 43202508 then (if q < 41492657 then (if q < 40677424 then (if q < 40393834 then (if q < 40224028 then (q == 40223129) else (if q < 40226638 then (q == 40224028) else (q == 40226638))) else (if q < 40488881 then (if q < 40480269 then (q == 40393834) else (q == 40480269)) else (if q < 40656077 then (q == 40488881) else (q == 40656077)))) else (if q < 41235517 then (if q < 41007955 then (q == 40677424) else (if q < 41112953 then (q == 41007955) else (q == 41112953))) else (if q < 41405615 then (if q < 41236416 then (q == 41235517) else (q == 41236416)) else (if q < 41440582 then (q == 41405615) else (q == 41440582))))) else (if q < 42418581 then (if q < 41860488 then (if q < 41671046 then (q == 41492657) else (if q < 41689887 then (q == 41671046) else (q == 41689887))) else (if q < 42125341 then (if q < 42122731 then (q == 41860488) else (q == 42122731)) else (if q < 42418003 then (q == 42125341) else (q == 42418003)))) else (if q < 42761233 then (if q < 42623068 then (if q < 42455872 then (q == 42418581) else (q == 42455872)) else (if q < 42683434 then (q == 42623068) else (q == 42683434))) else (if q < 42872876 then (if q < 42853532 then (q == 42761233) else (q == 42853532)) else (if q < 43094705 then (q == 42872876) else (q == 43094705)))))) else (if q < 44956685 then (if q < 44017741 then (if q < 43430969 then (if q < 43203407 then (q == 43202508) else (if q < 43319326 then (q == 43203407) else (q == 43319326))) else (if q < 43601067 then (if q < 43459648 then (q == 43430969) else (q == 43459648)) else (if q < 43865920 then (q == 43601067) else (q == 43865920)))) else (if q < 44501812 then (if q < 44209150 then (if q < 44206540 then (q == 44017741) else (q == 44206540)) else (if q < 44384994 then (q == 44209150) else (q == 44384994))) else (if q < 44650425 then (if q < 44613455 then (q == 44501812) else (q == 44613455)) else (if q < 44767243 then (q == 44650425) else (q == 44767243))))) else (if q < 45949729 then (if q < 45286317 then (if q < 45200227 then (q == 44956685) else (if q < 45218928 then (q == 45200227) else (q == 45218928))) else (if q < 45514778 then (if q < 45397960 then (q == 45286317) else (q == 45397960)) else (if q < 45832911 then (q == 45514778) else (q == 45832911)))) else (if q < 46468803 then (if q < 46298705 then (if q < 45968466 then (q == 45949729) else (q == 45968466)) else (if q < 46401093 then (q == 46298705) else (q == 46401093))) else (if q < 46697264 then (if q < 46580446 then (q == 46468803) else (q == 46580446)) else (if q < 46734234 then (q == 46697264) else (q == 46734234))))))) else (if q < 51143297 then (if q < 48664255 then (if q < 47744012 then (if q < 47416383 then (if q < 47185919 then (q == 46980854) else (if q < 47413481 then (q == 47185919) else (q == 47413481))) else (if q < 47481769 then (if q < 47481191 then (q == 47416383) else (q == 47481191)) else (if q < 47583579 then (q == 47481769) else (q == 47583579)))) else (if q < 48163918 then (if q < 47746622 then (q == 47744012) else (if q < 47916720 then (q == 47746622) else (q == 47916720))) else (if q < 48494157 then (if q < 48428771 then (q == 48163918) else (q == 48428771)) else (if q < 48595967 then (q == 48494157) else (q == 48595967))))) else (if q < 49497290 then (if q < 48947845 then (if q < 48926498 then (q == 48664255) else (if q < 48929108 then (q == 48926498) else (q == 48929108))) else (if q < 49176306 then (if q < 49064663 then (q == 48947845) else (q == 49064663)) else (if q < 49380472 then (q == 49176306) else (q == 49380472)))) else (if q < 50512580 then (if q < 49763078 then (if q < 49676643 then (q == 49497290) else (q == 49676643)) else (if q < 50395762 then (q == 49763078) else (q == 50395762))) else (if q < 50679776 then (if q < 50562958 then (q == 50512580) else (q == 50562958)) else (if q < 51031654 then (q == 50679776) else (q == 51031654)))))) else (if q < 55242627 then (if q < 52646767 then (if q < 52044042 then (if q < 51260115 then (q == 51143297) else (if q < 51464281 then (q == 51260115) else (q == 51464281))) else (if q < 52476669 then (if q < 52146430 then (q == 52044042) else (q == 52146430)) else (if q < 52479571 then (q == 52476669) else (q == 52479571)))) else (if q < 53491959 then (if q < 53227106 then (if q < 53158818 then (q == 52646767) else (q == 53158818)) else (if q < 53489349 then (q == 53227106) else (q == 53489349))) else (if q < 54239494 then (if q < 53659155 then (q == 53491959) else (q == 53659155)) else (if q < 55125809 then (q == 54239494) else (q == 55125809))))) else (if q < 58950197 then (if q < 57209618 then (if q < 55683902 then (q == 55242627) else (if q < 56866388 then (q == 55683902) else (q == 56866388))) else (if q < 58222006 then (if q < 57767711 then (q == 57209618) else (q == 57767711)) else (if q < 58780099 then (q == 58222006) else (q == 58780099)))) else (if q < 61929576 then (if q < 60747090 then (if q < 59962585 then (q == 58950197) else (q == 59962585)) else (if q < 61429239 then (q == 60747090) else (q == 61429239))) else (if q < 64525436 then (if q < 63513048 then (q == 61929576) else (q == 63513048)) else (if q < 66492427 then (q == 64525436) else (q == 66492427)))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 247939684 32617290 hit5) (upCost.drop 0) 5 66464509 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 21) 3 66492427 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 21) 2 45103111 21389316 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 20) 3 66492427 0 = false := by
  change scan (hit5) (21389316 :: downCost.drop 21) 3 66492427 0 = false
  exact scan_reassemble (hit5) 21389316 (downCost.drop 21) 3 66492427 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 20) 2 45246258 21246169 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 19) 3 66492427 0 = false := by
  change scan (hit5) (21246169 :: downCost.drop 20) 3 66492427 0 = false
  exact scan_reassemble (hit5) 21246169 (downCost.drop 20) 3 66492427 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 19) 2 45486989 21005438 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 18) 3 66492427 0 = false := by
  change scan (hit5) (21005438 :: downCost.drop 19) 3 66492427 0 = false
  exact scan_reassemble (hit5) 21005438 (downCost.drop 19) 3 66492427 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 18) 2 45574596 20917831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 17) 3 66492427 0 = false := by
  change scan (hit5) (20917831 :: downCost.drop 18) 3 66492427 0 = false
  exact scan_reassemble (hit5) 20917831 (downCost.drop 18) 3 66492427 0
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 17) 2 46072860 20419567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 16) 3 66492427 0 = false := by
  change scan (hit5) (20419567 :: downCost.drop 17) 3 66492427 0 = false
  exact scan_reassemble (hit5) 20419567 (downCost.drop 17) 3 66492427 0
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 16) 2 46185365 20307062 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 15) 3 66492427 0 = false := by
  change scan (hit5) (20307062 :: downCost.drop 16) 3 66492427 0 = false
  exact scan_reassemble (hit5) 20307062 (downCost.drop 16) 3 66492427 0
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 15) 2 46550730 19941697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 14) 3 66492427 0 = false := by
  change scan (hit5) (19941697 :: downCost.drop 15) 3 66492427 0 = false
  exact scan_reassemble (hit5) 19941697 (downCost.drop 15) 3 66492427 0
    (by decide) (by decide) down5Chunk12 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 14) 2 46960474 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 13) 3 66492427 0 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 3 66492427 0 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 3 66492427 0
    (by decide) (by decide) down5Chunk14 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 14) 2 47259993 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 14) 1 27728040 38764387 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 13) 2 47259993 19232434 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 47259993 19232434 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 47259993 19232434
    (by decide) (by decide) down5Chunk17 down5Chunk18

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 12) 3 66492427 0 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 3 66492427 0 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 3 66492427 0
    (by decide) (by decide) down5Chunk16 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 14) 2 47751446 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 14) 1 28219493 38272934 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 13) 2 47751446 18740981 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 47751446 18740981 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 47751446 18740981
    (by decide) (by decide) down5Chunk21 down5Chunk22

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 13) 1 28519012 37973415 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 12) 2 47751446 18740981 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 47751446 18740981 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 47751446 18740981
    (by decide) (by decide) down5Chunk23 down5Chunk24

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 11) 3 66492427 0 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 3 66492427 0 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 3 66492427 0
    (by decide) (by decide) down5Chunk20 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 14) 2 48296782 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 14) 1 28764829 37727598 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 13) 2 48296782 18195645 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 48296782 18195645 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 48296782 18195645
    (by decide) (by decide) down5Chunk27 down5Chunk28

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 13) 1 29064348 37428079 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 12) 2 48296782 18195645 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 48296782 18195645 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 48296782 18195645
    (by decide) (by decide) down5Chunk29 down5Chunk30

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan (hit5) (downCost.drop 12) 1 29555801 36936626 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan (hit5) (downCost.drop 11) 2 48296782 18195645 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 48296782 18195645 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 48296782 18195645
    (by decide) (by decide) down5Chunk31 down5Chunk32

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan (hit5) (downCost.drop 10) 3 66492427 0 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 3 66492427 0 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 3 66492427 0
    (by decide) (by decide) down5Chunk26 down5Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan (hit5) (downCost.drop 14) 2 48491188 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan (hit5) (downCost.drop 14) 1 28959235 37533192 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan (hit5) (downCost.drop 13) 2 48491188 18001239 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 48491188 18001239 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 48491188 18001239
    (by decide) (by decide) down5Chunk35 down5Chunk36

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan (hit5) (downCost.drop 13) 1 29258754 37233673 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan (hit5) (downCost.drop 12) 2 48491188 18001239 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 48491188 18001239 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 48491188 18001239
    (by decide) (by decide) down5Chunk37 down5Chunk38

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan (hit5) (downCost.drop 12) 1 29750207 36742220 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan (hit5) (downCost.drop 11) 2 48491188 18001239 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 48491188 18001239 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 48491188 18001239
    (by decide) (by decide) down5Chunk39 down5Chunk40

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan (hit5) (downCost.drop 11) 1 30295543 36196884 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan (hit5) (downCost.drop 10) 2 48491188 18001239 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 48491188 18001239 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 48491188 18001239
    (by decide) (by decide) down5Chunk41 down5Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan (hit5) (downCost.drop 9) 3 66492427 0 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 3 66492427 0 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 3 66492427 0
    (by decide) (by decide) down5Chunk34 down5Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan (hit5) (downCost.drop 14) 2 49564439 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan (hit5) (downCost.drop 14) 1 30032486 36459941 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan (hit5) (downCost.drop 13) 2 49564439 16927988 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 49564439 16927988 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 49564439 16927988
    (by decide) (by decide) down5Chunk45 down5Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan (hit5) (downCost.drop 13) 1 30332005 36160422 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan (hit5) (downCost.drop 12) 2 49564439 16927988 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 49564439 16927988 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 49564439 16927988
    (by decide) (by decide) down5Chunk47 down5Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan (hit5) (downCost.drop 12) 1 30823458 35668969 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan (hit5) (downCost.drop 11) 2 49564439 16927988 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 49564439 16927988 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 49564439 16927988
    (by decide) (by decide) down5Chunk49 down5Chunk50

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan (hit5) (downCost.drop 11) 1 31368794 35123633 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan (hit5) (downCost.drop 10) 2 49564439 16927988 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 49564439 16927988 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 49564439 16927988
    (by decide) (by decide) down5Chunk51 down5Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan (hit5) (downCost.drop 10) 1 31563200 34929227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan (hit5) (downCost.drop 9) 2 49564439 16927988 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 49564439 16927988 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 49564439 16927988
    (by decide) (by decide) down5Chunk53 down5Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan (hit5) (downCost.drop 8) 3 66492427 0 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 3 66492427 0 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 3 66492427 0
    (by decide) (by decide) down5Chunk44 down5Chunk55

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan (hit5) (downCost.drop 14) 2 49800375 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan (hit5) (downCost.drop 14) 1 30268422 36224005 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan (hit5) (downCost.drop 13) 2 49800375 16692052 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 49800375 16692052 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 49800375 16692052
    (by decide) (by decide) down5Chunk57 down5Chunk58

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan (hit5) (downCost.drop 13) 1 30567941 35924486 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan (hit5) (downCost.drop 12) 2 49800375 16692052 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 49800375 16692052 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 49800375 16692052
    (by decide) (by decide) down5Chunk59 down5Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan (hit5) (downCost.drop 12) 1 31059394 35433033 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan (hit5) (downCost.drop 11) 2 49800375 16692052 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 49800375 16692052 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 49800375 16692052
    (by decide) (by decide) down5Chunk61 down5Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan (hit5) (downCost.drop 11) 1 31604730 34887697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan (hit5) (downCost.drop 10) 2 49800375 16692052 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 49800375 16692052 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 49800375 16692052
    (by decide) (by decide) down5Chunk63 down5Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan (hit5) (downCost.drop 10) 1 31799136 34693291 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan (hit5) (downCost.drop 9) 2 49800375 16692052 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 49800375 16692052 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 49800375 16692052
    (by decide) (by decide) down5Chunk65 down5Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan (hit5) (downCost.drop 9) 1 32872387 33620040 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan (hit5) (downCost.drop 8) 2 49800375 16692052 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 2 49800375 16692052 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 2 49800375 16692052
    (by decide) (by decide) down5Chunk67 down5Chunk68

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan (hit5) (downCost.drop 7) 3 66492427 0 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 3 66492427 0 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 3 66492427 0
    (by decide) (by decide) down5Chunk56 down5Chunk69

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan (hit5) (downCost.drop 14) 2 50294752 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan (hit5) (downCost.drop 14) 1 30762799 35729628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan (hit5) (downCost.drop 13) 2 50294752 16197675 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 50294752 16197675 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 50294752 16197675
    (by decide) (by decide) down5Chunk71 down5Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan (hit5) (downCost.drop 13) 1 31062318 35430109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan (hit5) (downCost.drop 12) 2 50294752 16197675 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 50294752 16197675 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 50294752 16197675
    (by decide) (by decide) down5Chunk73 down5Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan (hit5) (downCost.drop 12) 1 31553771 34938656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan (hit5) (downCost.drop 11) 2 50294752 16197675 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 50294752 16197675 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 50294752 16197675
    (by decide) (by decide) down5Chunk75 down5Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan (hit5) (downCost.drop 11) 1 32099107 34393320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan (hit5) (downCost.drop 10) 2 50294752 16197675 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 50294752 16197675 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 50294752 16197675
    (by decide) (by decide) down5Chunk77 down5Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan (hit5) (downCost.drop 10) 1 32293513 34198914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan (hit5) (downCost.drop 9) 2 50294752 16197675 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 50294752 16197675 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 50294752 16197675
    (by decide) (by decide) down5Chunk79 down5Chunk80

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk82 : scan (hit5) (downCost.drop 9) 1 33366764 33125663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk83 : scan (hit5) (downCost.drop 8) 2 50294752 16197675 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 2 50294752 16197675 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 2 50294752 16197675
    (by decide) (by decide) down5Chunk81 down5Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk84 : scan (hit5) (downCost.drop 8) 1 33602700 32889727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk85 : scan (hit5) (downCost.drop 7) 2 50294752 16197675 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 2 50294752 16197675 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 2 50294752 16197675
    (by decide) (by decide) down5Chunk83 down5Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk86 : scan (hit5) (downCost.drop 6) 3 66492427 0 = false := by
  change scan (hit5) (16197675 :: downCost.drop 7) 3 66492427 0 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 7) 3 66492427 0
    (by decide) (by decide) down5Chunk70 down5Chunk85

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk87 : scan (hit5) (downCost.drop 14) 2 50553505 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk88 : scan (hit5) (downCost.drop 14) 1 31021552 35470875 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk89 : scan (hit5) (downCost.drop 13) 2 50553505 15938922 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 50553505 15938922 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 50553505 15938922
    (by decide) (by decide) down5Chunk87 down5Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk90 : scan (hit5) (downCost.drop 13) 1 31321071 35171356 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk91 : scan (hit5) (downCost.drop 12) 2 50553505 15938922 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 50553505 15938922 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 50553505 15938922
    (by decide) (by decide) down5Chunk89 down5Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk92 : scan (hit5) (downCost.drop 12) 1 31812524 34679903 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk93 : scan (hit5) (downCost.drop 11) 2 50553505 15938922 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 50553505 15938922 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 50553505 15938922
    (by decide) (by decide) down5Chunk91 down5Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk94 : scan (hit5) (downCost.drop 11) 1 32357860 34134567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk95 : scan (hit5) (downCost.drop 10) 2 50553505 15938922 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 50553505 15938922 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 50553505 15938922
    (by decide) (by decide) down5Chunk93 down5Chunk94

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk96 : scan (hit5) (downCost.drop 10) 1 32552266 33940161 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk97 : scan (hit5) (downCost.drop 9) 2 50553505 15938922 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 50553505 15938922 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 50553505 15938922
    (by decide) (by decide) down5Chunk95 down5Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk98 : scan (hit5) (downCost.drop 9) 1 33625517 32866910 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk99 : scan (hit5) (downCost.drop 8) 2 50553505 15938922 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 2 50553505 15938922 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 2 50553505 15938922
    (by decide) (by decide) down5Chunk97 down5Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk100 : scan (hit5) (downCost.drop 8) 1 33861453 32630974 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk101 : scan (hit5) (downCost.drop 7) 2 50553505 15938922 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 2 50553505 15938922 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 2 50553505 15938922
    (by decide) (by decide) down5Chunk99 down5Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk102 : scan (hit5) (downCost.drop 7) 1 34355830 32136597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk103 : scan (hit5) (downCost.drop 6) 2 50553505 15938922 = false := by
  change scan (hit5) (16197675 :: downCost.drop 7) 2 50553505 15938922 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 7) 2 50553505 15938922
    (by decide) (by decide) down5Chunk101 down5Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk104 : scan (hit5) (downCost.drop 5) 3 66492427 0 = false := by
  change scan (hit5) (15938922 :: downCost.drop 6) 3 66492427 0 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 6) 3 66492427 0
    (by decide) (by decide) down5Chunk86 down5Chunk103

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk105 : scan (hit5) (downCost.drop 14) 2 52278006 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk106 : scan (hit5) (downCost.drop 14) 1 32746053 33746374 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk107 : scan (hit5) (downCost.drop 13) 2 52278006 14214421 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 52278006 14214421 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 52278006 14214421
    (by decide) (by decide) down5Chunk105 down5Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk108 : scan (hit5) (downCost.drop 13) 1 33045572 33446855 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk109 : scan (hit5) (downCost.drop 12) 2 52278006 14214421 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 52278006 14214421 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 52278006 14214421
    (by decide) (by decide) down5Chunk107 down5Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk110 : scan (hit5) (downCost.drop 12) 1 33537025 32955402 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk111 : scan (hit5) (downCost.drop 11) 2 52278006 14214421 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 52278006 14214421 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 52278006 14214421
    (by decide) (by decide) down5Chunk109 down5Chunk110

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk112 : scan (hit5) (downCost.drop 11) 1 34082361 32410066 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk113 : scan (hit5) (downCost.drop 10) 2 52278006 14214421 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 52278006 14214421 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 52278006 14214421
    (by decide) (by decide) down5Chunk111 down5Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk114 : scan (hit5) (downCost.drop 10) 1 34276767 32215660 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk115 : scan (hit5) (downCost.drop 9) 2 52278006 14214421 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 52278006 14214421 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 52278006 14214421
    (by decide) (by decide) down5Chunk113 down5Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk116 : scan (hit5) (downCost.drop 9) 1 35350018 31142409 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk117 : scan (hit5) (downCost.drop 8) 2 52278006 14214421 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 2 52278006 14214421 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 2 52278006 14214421
    (by decide) (by decide) down5Chunk115 down5Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk118 : scan (hit5) (downCost.drop 8) 1 35585954 30906473 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk119 : scan (hit5) (downCost.drop 7) 2 52278006 14214421 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 2 52278006 14214421 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 2 52278006 14214421
    (by decide) (by decide) down5Chunk117 down5Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk120 : scan (hit5) (downCost.drop 7) 1 36080331 30412096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk121 : scan (hit5) (downCost.drop 6) 2 52278006 14214421 = false := by
  change scan (hit5) (16197675 :: downCost.drop 7) 2 52278006 14214421 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 7) 2 52278006 14214421
    (by decide) (by decide) down5Chunk119 down5Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk122 : scan (hit5) (downCost.drop 6) 1 36339084 30153343 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk123 : scan (hit5) (downCost.drop 5) 2 52278006 14214421 = false := by
  change scan (hit5) (15938922 :: downCost.drop 6) 2 52278006 14214421 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 6) 2 52278006 14214421
    (by decide) (by decide) down5Chunk121 down5Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk124 : scan (hit5) (downCost.drop 4) 3 66492427 0 = false := by
  change scan (hit5) (14214421 :: downCost.drop 5) 3 66492427 0 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 5) 3 66492427 0
    (by decide) (by decide) down5Chunk104 down5Chunk123

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk125 : scan (hit5) (downCost.drop 14) 2 54323231 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk126 : scan (hit5) (downCost.drop 14) 1 34791278 31701149 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk127 : scan (hit5) (downCost.drop 13) 2 54323231 12169196 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 54323231 12169196 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 54323231 12169196
    (by decide) (by decide) down5Chunk125 down5Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk128 : scan (hit5) (downCost.drop 13) 1 35090797 31401630 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk129 : scan (hit5) (downCost.drop 12) 2 54323231 12169196 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 54323231 12169196 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 54323231 12169196
    (by decide) (by decide) down5Chunk127 down5Chunk128

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk130 : scan (hit5) (downCost.drop 12) 1 35582250 30910177 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk131 : scan (hit5) (downCost.drop 11) 2 54323231 12169196 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 54323231 12169196 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 54323231 12169196
    (by decide) (by decide) down5Chunk129 down5Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk132 : scan (hit5) (downCost.drop 11) 1 36127586 30364841 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk133 : scan (hit5) (downCost.drop 10) 2 54323231 12169196 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 54323231 12169196 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 54323231 12169196
    (by decide) (by decide) down5Chunk131 down5Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk134 : scan (hit5) (downCost.drop 10) 1 36321992 30170435 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk135 : scan (hit5) (downCost.drop 9) 2 54323231 12169196 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 54323231 12169196 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 54323231 12169196
    (by decide) (by decide) down5Chunk133 down5Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk136 : scan (hit5) (downCost.drop 9) 1 37395243 29097184 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk137 : scan (hit5) (downCost.drop 8) 2 54323231 12169196 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 2 54323231 12169196 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 2 54323231 12169196
    (by decide) (by decide) down5Chunk135 down5Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk138 : scan (hit5) (downCost.drop 8) 1 37631179 28861248 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk139 : scan (hit5) (downCost.drop 7) 2 54323231 12169196 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 2 54323231 12169196 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 2 54323231 12169196
    (by decide) (by decide) down5Chunk137 down5Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk140 : scan (hit5) (downCost.drop 7) 1 38125556 28366871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk141 : scan (hit5) (downCost.drop 6) 2 54323231 12169196 = false := by
  change scan (hit5) (16197675 :: downCost.drop 7) 2 54323231 12169196 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 7) 2 54323231 12169196
    (by decide) (by decide) down5Chunk139 down5Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk142 : scan (hit5) (downCost.drop 6) 1 38384309 28108118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk143 : scan (hit5) (downCost.drop 5) 2 54323231 12169196 = false := by
  change scan (hit5) (15938922 :: downCost.drop 6) 2 54323231 12169196 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 6) 2 54323231 12169196
    (by decide) (by decide) down5Chunk141 down5Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk144 : scan (hit5) (downCost.drop 5) 1 40108810 26383617 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk145 : scan (hit5) (downCost.drop 4) 2 54323231 12169196 = false := by
  change scan (hit5) (14214421 :: downCost.drop 5) 2 54323231 12169196 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 5) 2 54323231 12169196
    (by decide) (by decide) down5Chunk143 down5Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk146 : scan (hit5) (downCost.drop 3) 3 66492427 0 = false := by
  change scan (hit5) (12169196 :: downCost.drop 4) 3 66492427 0 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 4) 3 66492427 0
    (by decide) (by decide) down5Chunk124 down5Chunk145

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk147 : scan (hit5) (downCost.drop 14) 2 55082666 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk148 : scan (hit5) (downCost.drop 14) 1 35550713 30941714 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk149 : scan (hit5) (downCost.drop 13) 2 55082666 11409761 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 55082666 11409761 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 55082666 11409761
    (by decide) (by decide) down5Chunk147 down5Chunk148

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk150 : scan (hit5) (downCost.drop 13) 1 35850232 30642195 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk151 : scan (hit5) (downCost.drop 12) 2 55082666 11409761 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 55082666 11409761 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 55082666 11409761
    (by decide) (by decide) down5Chunk149 down5Chunk150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk152 : scan (hit5) (downCost.drop 12) 1 36341685 30150742 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk153 : scan (hit5) (downCost.drop 11) 2 55082666 11409761 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 55082666 11409761 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 55082666 11409761
    (by decide) (by decide) down5Chunk151 down5Chunk152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk154 : scan (hit5) (downCost.drop 11) 1 36887021 29605406 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk155 : scan (hit5) (downCost.drop 10) 2 55082666 11409761 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 55082666 11409761 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 55082666 11409761
    (by decide) (by decide) down5Chunk153 down5Chunk154

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk156 : scan (hit5) (downCost.drop 10) 1 37081427 29411000 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk157 : scan (hit5) (downCost.drop 9) 2 55082666 11409761 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 55082666 11409761 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 55082666 11409761
    (by decide) (by decide) down5Chunk155 down5Chunk156

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk158 : scan (hit5) (downCost.drop 9) 1 38154678 28337749 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk159 : scan (hit5) (downCost.drop 8) 2 55082666 11409761 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 2 55082666 11409761 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 2 55082666 11409761
    (by decide) (by decide) down5Chunk157 down5Chunk158

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk160 : scan (hit5) (downCost.drop 8) 1 38390614 28101813 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk161 : scan (hit5) (downCost.drop 7) 2 55082666 11409761 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 2 55082666 11409761 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 2 55082666 11409761
    (by decide) (by decide) down5Chunk159 down5Chunk160

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk162 : scan (hit5) (downCost.drop 7) 1 38884991 27607436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk163 : scan (hit5) (downCost.drop 6) 2 55082666 11409761 = false := by
  change scan (hit5) (16197675 :: downCost.drop 7) 2 55082666 11409761 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 7) 2 55082666 11409761
    (by decide) (by decide) down5Chunk161 down5Chunk162

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk164 : scan (hit5) (downCost.drop 6) 1 39143744 27348683 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk165 : scan (hit5) (downCost.drop 5) 2 55082666 11409761 = false := by
  change scan (hit5) (15938922 :: downCost.drop 6) 2 55082666 11409761 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 6) 2 55082666 11409761
    (by decide) (by decide) down5Chunk163 down5Chunk164

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk166 : scan (hit5) (downCost.drop 5) 1 40868245 25624182 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk167 : scan (hit5) (downCost.drop 4) 2 55082666 11409761 = false := by
  change scan (hit5) (14214421 :: downCost.drop 5) 2 55082666 11409761 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 5) 2 55082666 11409761
    (by decide) (by decide) down5Chunk165 down5Chunk166

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk168 : scan (hit5) (downCost.drop 4) 1 42913470 23578957 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk169 : scan (hit5) (downCost.drop 3) 2 55082666 11409761 = false := by
  change scan (hit5) (12169196 :: downCost.drop 4) 2 55082666 11409761 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 4) 2 55082666 11409761
    (by decide) (by decide) down5Chunk167 down5Chunk168

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk170 : scan (hit5) (downCost.drop 2) 3 66492427 0 = false := by
  change scan (hit5) (11409761 :: downCost.drop 3) 3 66492427 0 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 3) 3 66492427 0
    (by decide) (by decide) down5Chunk146 down5Chunk169

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk171 : scan (hit5) (downCost.drop 14) 2 55477752 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk172 : scan (hit5) (downCost.drop 14) 1 35945799 30546628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk173 : scan (hit5) (downCost.drop 13) 2 55477752 11014675 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 55477752 11014675 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 55477752 11014675
    (by decide) (by decide) down5Chunk171 down5Chunk172

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk174 : scan (hit5) (downCost.drop 13) 1 36245318 30247109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk175 : scan (hit5) (downCost.drop 12) 2 55477752 11014675 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 55477752 11014675 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 55477752 11014675
    (by decide) (by decide) down5Chunk173 down5Chunk174

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk176 : scan (hit5) (downCost.drop 12) 1 36736771 29755656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk177 : scan (hit5) (downCost.drop 11) 2 55477752 11014675 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 55477752 11014675 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 55477752 11014675
    (by decide) (by decide) down5Chunk175 down5Chunk176

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk178 : scan (hit5) (downCost.drop 11) 1 37282107 29210320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk179 : scan (hit5) (downCost.drop 10) 2 55477752 11014675 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 55477752 11014675 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 55477752 11014675
    (by decide) (by decide) down5Chunk177 down5Chunk178

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk180 : scan (hit5) (downCost.drop 10) 1 37476513 29015914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk181 : scan (hit5) (downCost.drop 9) 2 55477752 11014675 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 55477752 11014675 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 55477752 11014675
    (by decide) (by decide) down5Chunk179 down5Chunk180

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk182 : scan (hit5) (downCost.drop 9) 1 38549764 27942663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk183 : scan (hit5) (downCost.drop 8) 2 55477752 11014675 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 2 55477752 11014675 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 2 55477752 11014675
    (by decide) (by decide) down5Chunk181 down5Chunk182

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk184 : scan (hit5) (downCost.drop 8) 1 38785700 27706727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk185 : scan (hit5) (downCost.drop 7) 2 55477752 11014675 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 2 55477752 11014675 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 2 55477752 11014675
    (by decide) (by decide) down5Chunk183 down5Chunk184

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk186 : scan (hit5) (downCost.drop 7) 1 39280077 27212350 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk187 : scan (hit5) (downCost.drop 6) 2 55477752 11014675 = false := by
  change scan (hit5) (16197675 :: downCost.drop 7) 2 55477752 11014675 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 7) 2 55477752 11014675
    (by decide) (by decide) down5Chunk185 down5Chunk186

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk188 : scan (hit5) (downCost.drop 6) 1 39538830 26953597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk189 : scan (hit5) (downCost.drop 5) 2 55477752 11014675 = false := by
  change scan (hit5) (15938922 :: downCost.drop 6) 2 55477752 11014675 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 6) 2 55477752 11014675
    (by decide) (by decide) down5Chunk187 down5Chunk188

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk190 : scan (hit5) (downCost.drop 5) 1 41263331 25229096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk191 : scan (hit5) (downCost.drop 4) 2 55477752 11014675 = false := by
  change scan (hit5) (14214421 :: downCost.drop 5) 2 55477752 11014675 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 5) 2 55477752 11014675
    (by decide) (by decide) down5Chunk189 down5Chunk190

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk192 : scan (hit5) (downCost.drop 4) 1 43308556 23183871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk193 : scan (hit5) (downCost.drop 3) 2 55477752 11014675 = false := by
  change scan (hit5) (12169196 :: downCost.drop 4) 2 55477752 11014675 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 4) 2 55477752 11014675
    (by decide) (by decide) down5Chunk191 down5Chunk192

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk194 : scan (hit5) (downCost.drop 3) 1 44067991 22424436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk195 : scan (hit5) (downCost.drop 2) 2 55477752 11014675 = false := by
  change scan (hit5) (11409761 :: downCost.drop 3) 2 55477752 11014675 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 3) 2 55477752 11014675
    (by decide) (by decide) down5Chunk193 down5Chunk194

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk196 : scan (hit5) (downCost.drop 1) 3 66492427 0 = false := by
  change scan (hit5) (11014675 :: downCost.drop 2) 3 66492427 0 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 2) 3 66492427 0
    (by decide) (by decide) down5Chunk170 down5Chunk195

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk197 : scan (hit5) (downCost.drop 14) 2 56299573 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk198 : scan (hit5) (downCost.drop 14) 1 36767620 29724807 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk199 : scan (hit5) (downCost.drop 13) 2 56299573 10192854 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 56299573 10192854 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 56299573 10192854
    (by decide) (by decide) down5Chunk197 down5Chunk198

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk200 : scan (hit5) (downCost.drop 13) 1 37067139 29425288 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk201 : scan (hit5) (downCost.drop 12) 2 56299573 10192854 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 56299573 10192854 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 56299573 10192854
    (by decide) (by decide) down5Chunk199 down5Chunk200

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk202 : scan (hit5) (downCost.drop 12) 1 37558592 28933835 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk203 : scan (hit5) (downCost.drop 11) 2 56299573 10192854 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 56299573 10192854 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 56299573 10192854
    (by decide) (by decide) down5Chunk201 down5Chunk202

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk204 : scan (hit5) (downCost.drop 11) 1 38103928 28388499 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk205 : scan (hit5) (downCost.drop 10) 2 56299573 10192854 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 56299573 10192854 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 56299573 10192854
    (by decide) (by decide) down5Chunk203 down5Chunk204

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk206 : scan (hit5) (downCost.drop 10) 1 38298334 28194093 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk207 : scan (hit5) (downCost.drop 9) 2 56299573 10192854 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 56299573 10192854 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 56299573 10192854
    (by decide) (by decide) down5Chunk205 down5Chunk206

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk208 : scan (hit5) (downCost.drop 9) 1 39371585 27120842 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk209 : scan (hit5) (downCost.drop 8) 2 56299573 10192854 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 2 56299573 10192854 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 2 56299573 10192854
    (by decide) (by decide) down5Chunk207 down5Chunk208

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk210 : scan (hit5) (downCost.drop 8) 1 39607521 26884906 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk211 : scan (hit5) (downCost.drop 7) 2 56299573 10192854 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 2 56299573 10192854 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 2 56299573 10192854
    (by decide) (by decide) down5Chunk209 down5Chunk210

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk212 : scan (hit5) (downCost.drop 7) 1 40101898 26390529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk213 : scan (hit5) (downCost.drop 6) 2 56299573 10192854 = false := by
  change scan (hit5) (16197675 :: downCost.drop 7) 2 56299573 10192854 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 7) 2 56299573 10192854
    (by decide) (by decide) down5Chunk211 down5Chunk212

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk214 : scan (hit5) (downCost.drop 6) 1 40360651 26131776 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk215 : scan (hit5) (downCost.drop 5) 2 56299573 10192854 = false := by
  change scan (hit5) (15938922 :: downCost.drop 6) 2 56299573 10192854 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 6) 2 56299573 10192854
    (by decide) (by decide) down5Chunk213 down5Chunk214

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk216 : scan (hit5) (downCost.drop 5) 1 42085152 24407275 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk217 : scan (hit5) (downCost.drop 4) 2 56299573 10192854 = false := by
  change scan (hit5) (14214421 :: downCost.drop 5) 2 56299573 10192854 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 5) 2 56299573 10192854
    (by decide) (by decide) down5Chunk215 down5Chunk216

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk218 : scan (hit5) (downCost.drop 4) 1 44130377 22362050 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk219 : scan (hit5) (downCost.drop 3) 2 56299573 10192854 = false := by
  change scan (hit5) (12169196 :: downCost.drop 4) 2 56299573 10192854 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 4) 2 56299573 10192854
    (by decide) (by decide) down5Chunk217 down5Chunk218

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk220 : scan (hit5) (downCost.drop 3) 1 44889812 21602615 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk221 : scan (hit5) (downCost.drop 2) 2 56299573 10192854 = false := by
  change scan (hit5) (11409761 :: downCost.drop 3) 2 56299573 10192854 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 3) 2 56299573 10192854
    (by decide) (by decide) down5Chunk219 down5Chunk220

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk222 : scan (hit5) (downCost.drop 2) 1 45284898 21207529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk223 : scan (hit5) (downCost.drop 1) 2 56299573 10192854 = false := by
  change scan (hit5) (11014675 :: downCost.drop 2) 2 56299573 10192854 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 2) 2 56299573 10192854
    (by decide) (by decide) down5Chunk221 down5Chunk222

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 3 66492427 0 = false := by
  change scan (hit5) (10192854 :: downCost.drop 1) 3 66492427 0 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 1) 3 66492427 0
    (by decide) (by decide) down5Chunk196 down5Chunk223

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 247939684 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 247939684 99081799 3 5 32617290 32589372 downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([10192854,11014675,11409761] : List ℕ).toFinset downCost.toFinset 3 11409761 32617290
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1.H3 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1.H3 := SparseExchangePoints.answer
