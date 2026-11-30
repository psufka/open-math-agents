import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib
import Mathlib.Tactic.Eval

namespace Sparse148Arithmetic
open Finset
open scoped Classical

def sums : List ℕ → ℕ → List ℕ
  | [], 0 => [0]
  | [], _+1 => []
  | _::_, 0 => [0]
  | w::ws,k+1 => sums ws (k+1) ++ (sums ws k).map (·+w)

private def clipped : List ℕ → ℕ → ℕ → ℕ → List ℕ
  | _, 0, lo, hi => if lo=0 ∧ 0<hi then [0] else []
  | [], _+1, _, _ => []
  | w::ws, k+1, lo, hi =>
    clipped ws (k+1) lo hi ++
      (if w<hi then (clipped ws k (lo-w) (hi-w)).map (·+w) else [])

private theorem clipped_iff (ws : List ℕ) (k lo hi q : ℕ) :
    q∈clipped ws k lo hi ↔ lo≤q ∧ q<hi ∧ q∈sums ws k := by
  induction ws generalizing k lo hi q with
  | nil =>
    cases k with
    | zero => by_cases h : lo=0 ∧ 0<hi <;> simp [clipped,sums,h] <;> omega
    | succ k => simp [clipped,sums]
  | cons w ws ih =>
    cases k with
    | zero => by_cases h : lo=0 ∧ 0<hi <;> simp [clipped,sums,h] <;> omega
    | succ k =>
      simp only [clipped,sums,List.mem_append,List.mem_map,ih]
      by_cases valid : w<hi
      · simp only [if_pos valid,List.mem_map,ih]
        constructor
        · rintro (⟨low,up,old⟩ | ⟨v,⟨low,up,found⟩,eq⟩)
          · exact ⟨low,up,Or.inl old⟩
          · exact ⟨by omega,by omega,Or.inr ⟨v,found,eq⟩⟩
        · rintro ⟨low,up,old|⟨v,hit,eq⟩⟩
          · exact Or.inl ⟨low,up,old⟩
          · exact Or.inr ⟨v,⟨by omega,by omega,hit⟩,eq⟩
      · simp only [if_neg valid,List.not_mem_nil,or_false]
        constructor
        · rintro ⟨low,up,old⟩
          exact ⟨low,up,Or.inl old⟩
        · rintro ⟨low,up,old|⟨v,hit,eq⟩⟩
          · exact ⟨low,up,old⟩
          · omega


private def v (i : ℕ) := (#[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823][i]?.getD 0)^4/240

private theorem sums_eq (indices : List ℕ) (w : ℕ → ℕ) (k : ℕ) :
    sums (indices.map w) k = (indices.sublistsLen k).map (fun s => (s.map w).sum) := by
  induction indices generalizing k with
  | nil =>
    cases k <;> simp [sums,List.sublistsLen_zero,List.sublistsLen_succ_nil]
  | cons i is ih =>
    cases k with
    | zero => simp [sums,List.sublistsLen_zero]
    | succ k =>
      simp [sums,List.sublistsLen_succ_cons,ih,List.map_append,List.map_map,
        Function.comp_def,Nat.add_comm]

private def lowValues (a b : ℕ) :=
  (clipped ((List.range 88).map v) 3 (a-2) (b-2)).map (·+2)

private def highValues (a b : ℕ) :=
  (List.range 6).flatMap (fun k =>
    let ups := (List.range' 51 17).map (fun i => v i - v 50)
    let downs := (List.range 51).map (fun i => v 50 - v i)
    (sums ups k).flatMap (fun u =>
      if u < b-156659319 then
        (clipped downs k (a-(156659319+u)) (b-(156659319+u))).map (fun d => 156659319+d+u)
      else []))

private def low (q : ℕ) : Prop := ∃ t ∈ (List.range 88).sublistsLen 3, q = (t.map v).sum + 2
private def high (q : ℕ) : Prop := ∃ k ≤ 5, ∃ a ∈ (List.range 51).sublistsLen k, ∃ b ∈ (List.range' 51 17).sublistsLen k, q = 156659319 + (a.map (fun i => v 50 - v i)).sum + (b.map (fun i => v i - v 50)).sum

private theorem low_mem (a b q : ℕ) (lo2 : 2 ≤ a) :
    q ∈ lowValues a b ↔ (a ≤ q ∧ q < b) ∧ low q := by
  simp only [lowValues, List.mem_map, clipped_iff, sums_eq, low]
  constructor
  · rintro ⟨x,⟨lo,hi,t,mem,eq⟩,qeq⟩
    exact ⟨⟨by omega,by omega⟩,t,mem,by omega⟩
  · rintro ⟨⟨lo,hi⟩,t,mem,eq⟩
    exact ⟨q-2,⟨by omega,by omega,t,mem,by omega⟩,by omega⟩

private theorem high_mem (a b q : ℕ) :
    q ∈ highValues a b ↔ (a ≤ q ∧ q < b) ∧ high q := by
  simp only [highValues,List.mem_flatMap,List.mem_range,sums_eq,List.mem_map,high]
  constructor
  · rintro ⟨k,hk,u,⟨y,hy,uy⟩,found⟩
    split at found
    · obtain ⟨d,hd,eq⟩ := List.mem_map.mp found
      rw [clipped_iff,sums_eq,List.mem_map] at hd
      obtain ⟨lo,hi,x,hx,xd⟩ := hd
      exact ⟨⟨by omega,by omega⟩,k,by omega,x,hx,y,hy,by omega⟩
    · exact False.elim (List.not_mem_nil found)
  · rintro ⟨⟨lo,hi⟩,k,hk,x,hx,y,hy,eq⟩
    let d := (x.map (fun i => v 50-v i)).sum
    let u := (y.map (fun i => v i-v 50)).sum
    have total : q = 156659319+d+u := eq
    refine ⟨k,by omega,u,⟨y,hy,rfl⟩,?_⟩
    rw [if_pos (show u < b-156659319 by omega)]
    apply List.mem_map.mpr
    refine ⟨d,?_ ,total.symm⟩
    rw [clipped_iff,sums_eq,List.mem_map]
    exact ⟨by omega,by omega,x,hx,rfl⟩

private def smallCount : List ℕ → ℕ
  | [] => 0
  | x :: xs => if x ∈ xs then smallCount xs else smallCount xs + 1

private theorem smallCount_eq (xs : List ℕ) : smallCount xs = xs.toFinset.card := by
  induction xs with
  | nil => simp [smallCount]
  | cons x xs ih =>
    by_cases h : x ∈ xs
    · have mem : x ∈ xs.toFinset := List.mem_toFinset.mpr h
      simp [smallCount, h, ih, Finset.insert_eq_of_mem mem]
    · have absent : x ∉ xs.toFinset := fun m => h (List.mem_toFinset.mp m)
      simp [smallCount, h, ih, Finset.card_insert_of_notMem absent]

private def half (k : ℕ) (b : Bool) (xs : List ℕ) : List ℕ :=
  xs.filter fun x => x.testBit k == b

private theorem half_mem (k : ℕ) (b : Bool) (xs : List ℕ) (x : ℕ) :
    x ∈ (half k b xs).toFinset ↔ x ∈ xs ∧ x.testBit k = b := by
  simp [half]

private def tally : ℕ → List ℕ → ℕ
  | 0, xs => smallCount xs
  | k + 1, xs => tally k (half k false xs) + tally k (half k true xs)

private theorem tally_eq (k : ℕ) (xs : List ℕ) : tally k xs = xs.toFinset.card := by
  induction k generalizing xs with
  | zero => exact smallCount_eq xs
  | succ k ih =>
    have disj : Disjoint (half k false xs).toFinset (half k true xs).toFinset := by
      apply Finset.disjoint_left.mpr
      intro x hl hr
      have l := ((half_mem k false xs x).mp hl).2
      have r := ((half_mem k true xs x).mp hr).2
      simp [l] at r
    have cover : (half k false xs).toFinset ∪ (half k true xs).toFinset = xs.toFinset := by
      ext x
      rw [Finset.mem_union, half_mem, half_mem, List.mem_toFinset]
      cases x.testBit k <;> simp
    change tally k (half k false xs) + tally k (half k true xs) = _
    rw [ih, ih, ← Finset.card_union_of_disjoint disj, cover]




private def downs : List ℕ := (List.range 51).map (fun i => v 50-v i)
private def ups : List ℕ := (List.range' 51 17).map (fun i => v i-v 50)

private def outputs (k : ℕ) (us : List ℕ) : List ℕ :=
  us.flatMap (fun u =>
    (clipped downs k (194529437-(156659319+u)) (196898389-(156659319+u))).map (fun d => 156659319+d+u))

private theorem in_outputs (k q : ℕ) (lo : 194529437≤q) (hi : q<196898389)
    (h : ∃ a ∈ (List.range 51).sublistsLen k, ∃ b ∈ (List.range' 51 17).sublistsLen k,
      q = 156659319 + (a.map (fun i => v 50-v i)).sum + (b.map (fun i => v i-v 50)).sum) :
    q∈outputs k (clipped ups k 0 40239070) := by
  obtain ⟨x,hx,y,hy,eq⟩ := h
  let d := (x.map (fun i => v 50-v i)).sum
  let u := (y.map (fun i => v i-v 50)).sum
  have total : q=156659319+d+u := eq
  simp only [outputs,List.mem_flatMap]
  refine ⟨u,?_,?_⟩
  · rw [clipped_iff,ups,sums_eq,List.mem_map]
    exact ⟨Nat.zero_le _,by omega,y,hy,rfl⟩
  · apply List.mem_map.mpr
    refine ⟨d,?_,total.symm⟩
    rw [clipped_iff,downs,sums_eq,List.mem_map]
    exact ⟨by omega,by omega,x,hx,rfl⟩

private theorem outputs_append (k : ℕ) (x y : List ℕ) :
    outputs k (x++y) = outputs k x ++ outputs k y := by
  simp only [outputs,List.flatMap_append]

private def lowHit (q : ℕ) : Bool := (if q < 195674694 then (if q < 195103346 then (if q < 194783947 then (if q < 194717375 then (if q < 194627231 then (if q < 194576883 then (if q < 194553006 then (if q < 194543734 then (if q < 194542656 then (q == 194534911) else (q == 194542656)) else (if q < 194547773 then (q == 194543734) else (if q < 194551179 then (q == 194547773) else (q == 194551179)))) else (if q < 194567835 then (if q < 194555627 then (q == 194553006) else (if q < 194557592 then (q == 194555627) else (q == 194557592))) else (if q < 194569692 then (q == 194567835) else (if q < 194571168 then (q == 194569692) else (q == 194571168))))) else (if q < 194609829 then (if q < 194582136 then (if q < 194578877 then (q == 194576883) else (q == 194578877)) else (if q < 194588931 then (q == 194582136) else (if q < 194595000 then (q == 194588931) else (q == 194595000)))) else (if q < 194614502 then (if q < 194612907 then (q == 194609829) else (if q < 194614328 then (q == 194612907) else (q == 194614328))) else (if q < 194620731 then (q == 194614502) else (if q < 194626102 then (q == 194620731) else (q == 194626102)))))) else (if q < 194709042 then (if q < 194666580 then (if q < 194632030 then (if q < 194631227 then (q == 194627231) else (q == 194631227)) else (if q < 194648797 then (q == 194632030) else (if q < 194661553 then (q == 194648797) else (q == 194661553)))) else (if q < 194678011 then (if q < 194667663 then (q == 194666580) else (if q < 194676538 then (q == 194667663) else (q == 194676538))) else (if q < 194686205 then (q == 194678011) else (if q < 194701034 then (q == 194686205) else (q == 194701034))))) else (if q < 194716114 then (if q < 194713931 then (if q < 194710133 then (q == 194709042) else (if q < 194710956 then (q == 194710133) else (q == 194710956))) else (if q < 194714838 then (q == 194713931) else (if q < 194715139 then (q == 194714838) else (q == 194715139)))) else (if q < 194716452 then (if q < 194716165 then (q == 194716114) else (if q < 194716223 then (q == 194716165) else (q == 194716223))) else (if q < 194716647 then (q == 194716452) else (if q < 194717270 then (q == 194716647) else (q == 194717270))))))) else (if q < 194747241 then (if q < 194725412 then (if q < 194722682 then (if q < 194719952 then (if q < 194719051 then (q == 194717375) else (q == 194719051)) else (if q < 194722573 then (q == 194719952) else (if q < 194722624 then (q == 194722573) else (q == 194722624)))) else (if q < 194723729 then (if q < 194722911 then (q == 194722682) else (if q < 194723106 then (q == 194722911) else (q == 194723106))) else (if q < 194723913 then (q == 194723729) else (if q < 194725236 then (q == 194723913) else (q == 194725236))))) else (if q < 194734337 then (if q < 194727878 then (if q < 194725510 then (q == 194725412) else (if q < 194726411 then (q == 194725510) else (q == 194726411))) else (if q < 194730349 then (q == 194727878) else (if q < 194730372 then (q == 194730349) else (q == 194730372)))) else (if q < 194742895 then (if q < 194736436 then (q == 194734337) else (if q < 194736808 then (q == 194736436) else (q == 194736808))) else (if q < 194747132 then (q == 194742895) else (if q < 194747183 then (q == 194747132) else (q == 194747183)))))) else (if q < 194756054 then (if q < 194749871 then (if q < 194747665 then (if q < 194747470 then (q == 194747241) else (q == 194747470)) else (if q < 194748288 then (q == 194747665) else (if q < 194748981 then (q == 194748288) else (q == 194748981)))) else (if q < 194754931 then (if q < 194750069 then (q == 194749871) else (if q < 194750970 then (q == 194750069) else (q == 194750970))) else (if q < 194755270 then (q == 194754931) else (if q < 194755440 then (q == 194755270) else (q == 194755440))))) else (if q < 194766593 then (if q < 194761367 then (if q < 194758896 then (q == 194756054) else (if q < 194760233 then (q == 194758896) else (q == 194760233))) else (if q < 194761419 then (q == 194761367) else (if q < 194764370 then (q == 194761419) else (q == 194764370)))) else (if q < 194773795 then (if q < 194767454 then (q == 194766593) else (if q < 194773052 then (q == 194767454) else (q == 194773052))) else (if q < 194779999 then (q == 194773795) else (if q < 194780254 then (q == 194779999) else (q == 194780254)))))))) else (if q < 194914443 then (if q < 194840889 then (if q < 194812717 then (if q < 194797186 then (if q < 194785525 then (if q < 194785457 then (q == 194783947) else (q == 194785457)) else (if q < 194790110 then (q == 194785525) else (if q < 194791015 then (q == 194790110) else (q == 194791015)))) else (if q < 194804684 then (if q < 194797611 then (q == 194797186) else (if q < 194800067 then (q == 194797611) else (q == 194800067))) else (if q < 194804813 then (q == 194804684) else (if q < 194806526 then (q == 194804813) else (q == 194806526))))) else (if q < 194826436 then (if q < 194818670 then (if q < 194817433 then (q == 194812717) else (if q < 194817930 then (q == 194817433) else (q == 194817930))) else (if q < 194821986 then (q == 194818670) else (if q < 194825740 then (q == 194821986) else (q == 194825740)))) else (if q < 194832682 then (if q < 194828445 then (q == 194826436) else (if q < 194831085 then (q == 194828445) else (q == 194831085))) else (if q < 194834430 then (q == 194832682) else (if q < 194834635 then (q == 194834430) else (q == 194834635)))))) else (if q < 194873072 then (if q < 194858448 then (if q < 194847609 then (if q < 194841172 then (q == 194840889) else (q == 194841172)) else (if q < 194850170 then (q == 194847609) else (if q < 194853004 then (q == 194850170) else (q == 194853004)))) else (if q < 194865448 then (if q < 194860103 then (q == 194858448) else (if q < 194861803 then (q == 194860103) else (q == 194861803))) else (if q < 194867461 then (q == 194865448) else (if q < 194868559 then (q == 194867461) else (q == 194868559))))) else (if q < 194888104 then (if q < 194878779 then (if q < 194873924 then (q == 194873072) else (if q < 194878396 then (q == 194873924) else (q == 194878396))) else (if q < 194884855 then (q == 194878779) else (if q < 194885547 then (q == 194884855) else (q == 194885547)))) else (if q < 194908106 then (if q < 194895096 then (q == 194888104) else (if q < 194897395 then (q == 194895096) else (q == 194897395))) else (if q < 194909414 then (q == 194908106) else (if q < 194913847 then (q == 194909414) else (q == 194913847))))))) else (if q < 194997395 then (if q < 194960199 then (if q < 194932772 then (if q < 194920306 then (if q < 194918940 then (q == 194914443) else (q == 194918940)) else (if q < 194925333 then (q == 194920306) else (if q < 194926034 then (q == 194925333) else (q == 194926034)))) else (if q < 194938599 then (if q < 194934162 then (q == 194932772) else (if q < 194937742 then (q == 194934162) else (q == 194937742))) else (if q < 194944865 then (q == 194938599) else (if q < 194948096 then (q == 194944865) else (q == 194948096))))) else (if q < 194973296 then (if q < 194962750 then (if q < 194960580 then (q == 194960199) else (if q < 194961817 then (q == 194960580) else (q == 194961817))) else (if q < 194964116 then (q == 194962750) else (if q < 194970953 then (q == 194964116) else (q == 194970953)))) else (if q < 194983989 then (if q < 194976683 then (q == 194973296) else (if q < 194977530 then (q == 194976683) else (q == 194977530))) else (if q < 194986627 then (q == 194983989) else (if q < 194996785 then (q == 194986627) else (q == 194996785)))))) else (if q < 195039154 then (if q < 195010366 then (if q < 195008548 then (if q < 195004744 then (q == 194997395) else (q == 195004744)) else (if q < 195008561 then (q == 195008548) else (if q < 195009975 then (q == 195008561) else (q == 195009975)))) else (if q < 195029349 then (if q < 195017490 then (q == 195010366) else (if q < 195021926 then (q == 195017490) else (q == 195021926))) else (if q < 195035187 then (q == 195029349) else (if q < 195036404 then (q == 195035187) else (q == 195036404))))) else (if q < 195076837 then (if q < 195059752 then (if q < 195051969 then (q == 195039154) else (if q < 195053369 then (q == 195051969) else (q == 195053369))) else (if q < 195061676 then (q == 195059752) else (if q < 195076683 then (q == 195061676) else (q == 195076683)))) else (if q < 195090777 then (if q < 195084392 then (q == 195076837) else (if q < 195084976 then (q == 195084392) else (q == 195084976))) else (if q < 195091435 then (q == 195090777) else (if q < 195095949 then (q == 195091435) else (q == 195095949))))))))) else (if q < 195344117 then (if q < 195233924 then (if q < 195196516 then (if q < 195161322 then (if q < 195123936 then (if q < 195108879 then (if q < 195105606 then (q == 195103346) else (q == 195105606)) else (if q < 195109290 then (q == 195108879) else (if q < 195115994 then (q == 195109290) else (q == 195115994)))) else (if q < 195143174 then (if q < 195124883 then (q == 195123936) else (if q < 195140992 then (q == 195124883) else (q == 195140992))) else (if q < 195149689 then (q == 195143174) else (if q < 195156148 then (q == 195149689) else (q == 195156148))))) else (if q < 195182213 then (if q < 195174802 then (if q < 195170727 then (q == 195161322) else (q == 195170727)) else (if q < 195174893 then (q == 195174802) else (if q < 195180707 then (q == 195174893) else (q == 195180707)))) else (if q < 195188612 then (if q < 195185066 then (q == 195182213) else (if q < 195185375 then (q == 195185066) else (q == 195185375))) else (if q < 195191525 then (q == 195188612) else (if q < 195191801 then (q == 195191525) else (q == 195191801)))))) else (if q < 195211405 then (if q < 195207618 then (if q < 195201311 then (if q < 195196897 then (q == 195196516) else (q == 195196897)) else (if q < 195202548 then (q == 195201311) else (if q < 195207567 then (q == 195202548) else (q == 195207567)))) else (if q < 195208100 then (if q < 195207676 then (q == 195207618) else (if q < 195207905 then (q == 195207676) else (q == 195207905))) else (if q < 195208723 then (q == 195208100) else (if q < 195210504 then (q == 195208723) else (q == 195210504))))) else (if q < 195220657 then (if q < 195216084 then (if q < 195213102 then (q == 195211405) else (if q < 195215366 then (q == 195213102) else (q == 195215366))) else (if q < 195219331 then (q == 195216084) else (if q < 195219641 then (q == 195219331) else (q == 195219641)))) else (if q < 195227277 then (if q < 195221116 then (q == 195220657) else (if q < 195221802 then (q == 195221116) else (q == 195221802))) else (if q < 195227889 then (q == 195227277) else (if q < 195229721 then (q == 195227889) else (q == 195229721))))))) else (if q < 195324241 then (if q < 195268728 then (if q < 195253534 then (if q < 195240434 then (if q < 195239289 then (q == 195233924) else (q == 195239289)) else (if q < 195248753 then (q == 195240434) else (if q < 195253426 then (q == 195248753) else (q == 195253426)))) else (if q < 195262500 then (if q < 195258046 then (q == 195253534) else (if q < 195262269 then (q == 195258046) else (q == 195262269))) else (if q < 195262657 then (q == 195262500) else (if q < 195265248 then (q == 195262657) else (q == 195265248))))) else (if q < 195293287 then (if q < 195288918 then (if q < 195286146 then (q == 195268728) else (if q < 195287307 then (q == 195286146) else (q == 195287307))) else (if q < 195290155 then (q == 195288918) else (if q < 195291520 then (q == 195290155) else (q == 195291520)))) else (if q < 195310722 then (if q < 195304263 then (q == 195293287) else (if q < 195308264 then (q == 195304263) else (q == 195308264))) else (if q < 195313439 then (q == 195310722) else (if q < 195324190 then (q == 195313439) else (q == 195324190)))))) else (if q < 195335281 then (if q < 195325607 then (if q < 195324528 then (if q < 195324299 then (q == 195324241) else (q == 195324299)) else (if q < 195324723 then (q == 195324528) else (if q < 195325346 then (q == 195324723) else (q == 195325346)))) else (if q < 195327127 then (if q < 195325883 then (q == 195325607) else (if q < 195326702 then (q == 195325883) else (q == 195326702))) else (if q < 195328028 then (q == 195327127) else (if q < 195331989 then (q == 195328028) else (q == 195331989))))) else (if q < 195336851 then (if q < 195336369 then (if q < 195335954 then (q == 195335281) else (if q < 195336318 then (q == 195335954) else (q == 195336318))) else (if q < 195336427 then (q == 195336369) else (if q < 195336656 then (q == 195336427) else (q == 195336656)))) else (if q < 195339255 then (if q < 195337474 then (q == 195336851) else (if q < 195338425 then (q == 195337474) else (q == 195338425))) else (if q < 195340156 then (q == 195339255) else (if q < 195344077 then (q == 195340156) else (q == 195344077)))))))) else (if q < 195500521 then (if q < 195407139 then (if q < 195367632 then (if q < 195350553 then (if q < 195348082 then (if q < 195344512 then (q == 195344117) else (q == 195344512)) else (if q < 195348912 then (q == 195348082) else (if q < 195350264 then (q == 195348912) else (q == 195350264)))) else (if q < 195357057 then (if q < 195352695 then (q == 195350553) else (if q < 195356640 then (q == 195352695) else (q == 195356640))) else (if q < 195366039 then (q == 195357057) else (if q < 195366228 then (q == 195366039) else (q == 195366228))))) else (if q < 195386797 then (if q < 195369849 then (if q < 195369185 then (q == 195367632) else (if q < 195369507 then (q == 195369185) else (q == 195369507))) else (if q < 195374669 then (q == 195369849) else (if q < 195381871 then (q == 195374669) else (q == 195381871)))) else (if q < 195401927 then (if q < 195393999 then (q == 195386797) else (if q < 195395468 then (q == 195393999) else (q == 195395468))) else (if q < 195405300 then (q == 195401927) else (if q < 195405980 then (q == 195405300) else (q == 195405980)))))) else (if q < 195441634 then (if q < 195426486 then (if q < 195415154 then (if q < 195408143 then (q == 195407139) else (q == 195408143)) else (if q < 195420271 then (q == 195415154) else (if q < 195424402 then (q == 195420271) else (q == 195424402)))) else (if q < 195434104 then (if q < 195430062 then (q == 195426486) else (if q < 195431684 then (q == 195430062) else (q == 195431684))) else (if q < 195437247 then (q == 195434104) else (if q < 195440432 then (q == 195437247) else (q == 195440432))))) else (if q < 195468983 then (if q < 195454634 then (if q < 195442190 then (q == 195441634) else (if q < 195442506 then (q == 195442190) else (q == 195442506))) else (if q < 195458491 then (q == 195454634) else (if q < 195459779 then (q == 195458491) else (q == 195459779)))) else (if q < 195489484 then (if q < 195474655 then (q == 195468983) else (if q < 195486472 then (q == 195474655) else (q == 195486472))) else (if q < 195498600 then (q == 195489484) else (if q < 195500014 then (q == 195498600) else (q == 195500014))))))) else (if q < 195591897 then (if q < 195561461 then (if q < 195534051 then (if q < 195524854 then (if q < 195521923 then (q == 195500521) else (q == 195521923)) else (if q < 195527132 then (q == 195524854) else (if q < 195530355 then (q == 195527132) else (q == 195530355)))) else (if q < 195547746 then (if q < 195537645 then (q == 195534051) else (if q < 195545367 then (q == 195537645) else (q == 195545367))) else (if q < 195551205 then (q == 195547746) else (if q < 195556053 then (q == 195551205) else (q == 195556053))))) else (if q < 195585606 then (if q < 195576429 then (if q < 195562262 then (q == 195561461) else (if q < 195565876 then (q == 195562262) else (q == 195565876))) else (if q < 195577091 then (q == 195576429) else (if q < 195580523 then (q == 195577091) else (q == 195580523)))) else (if q < 195590850 then (if q < 195590741 then (q == 195585606) else (if q < 195590792 then (q == 195590741) else (q == 195590792))) else (if q < 195591079 then (q == 195590850) else (if q < 195591274 then (q == 195591079) else (q == 195591274)))))) else (if q < 195614727 then (if q < 195598540 then (if q < 195593678 then (if q < 195592705 then (q == 195591897) else (q == 195592705)) else (if q < 195594579 then (q == 195593678) else (if q < 195597734 then (q == 195594579) else (q == 195597734)))) else (if q < 195604976 then (if q < 195601545 then (q == 195598540) else (if q < 195602505 then (q == 195601545) else (q == 195602505))) else (if q < 195605768 then (q == 195604976) else (if q < 195611063 then (q == 195605768) else (q == 195611063))))) else (if q < 195643668 then (if q < 195634838 then (if q < 195623608 then (q == 195614727) else (if q < 195628542 then (q == 195623608) else (q == 195628542))) else (if q < 195641142 then (q == 195634838) else (if q < 195641220 then (q == 195641142) else (q == 195641220)))) else (if q < 195652672 then (if q < 195648422 then (q == 195643668) else (if q < 195649033 then (q == 195648422) else (q == 195649033))) else (if q < 195654185 then (q == 195652672) else (if q < 195666475 then (q == 195654185) else (q == 195666475)))))))))) else (if q < 196190041 then (if q < 195915185 then (if q < 195788474 then (if q < 195753436 then (if q < 195706658 then (if q < 195690972 then (if q < 195681924 then (if q < 195676519 then (q == 195674694) else (q == 195676519)) else (if q < 195682694 then (q == 195681924) else (if q < 195690893 then (q == 195682694) else (q == 195690893)))) else (if q < 195696613 then (if q < 195693052 then (q == 195690972) else (if q < 195695161 then (q == 195693052) else (q == 195695161))) else (if q < 195698034 then (q == 195696613) else (if q < 195705180 then (q == 195698034) else (q == 195705180))))) else (if q < 195750212 then (if q < 195731404 then (if q < 195709057 then (q == 195706658) else (q == 195709057)) else (if q < 195746062 then (q == 195731404) else (if q < 195747803 then (q == 195746062) else (q == 195747803)))) else (if q < 195753012 then (if q < 195752903 then (q == 195750212) else (if q < 195752954 then (q == 195752903) else (q == 195752954))) else (if q < 195753023 then (q == 195753012) else (if q < 195753241 then (q == 195753023) else (q == 195753241)))))) else (if q < 195767138 then (if q < 195757765 then (if q < 195754059 then (if q < 195753722 then (q == 195753436) else (q == 195753722)) else (if q < 195755840 then (q == 195754059) else (if q < 195756741 then (q == 195755840) else (q == 195756741)))) else (if q < 195760702 then (if q < 195759563 then (q == 195757765) else (if q < 195759965 then (q == 195759563) else (q == 195759965))) else (if q < 195760764 then (q == 195760702) else (if q < 195764667 then (q == 195760764) else (q == 195764667))))) else (if q < 195781303 then (if q < 195773225 then (if q < 195768369 then (q == 195767138) else (if q < 195769893 then (q == 195768369) else (q == 195769893))) else (if q < 195774929 then (q == 195773225) else (if q < 195777599 then (q == 195774929) else (q == 195777599)))) else (if q < 195785770 then (if q < 195781473 then (q == 195781303) else (if q < 195783384 then (q == 195781473) else (q == 195783384))) else (if q < 195787182 then (q == 195785770) else (if q < 195788419 then (q == 195787182) else (q == 195788419))))))) else (if q < 195829993 then (if q < 195800964 then (if q < 195797235 then (if q < 195795716 then (if q < 195793142 then (q == 195788474) else (q == 195793142)) else (if q < 195797126 then (q == 195795716) else (if q < 195797177 then (q == 195797126) else (q == 195797177)))) else (if q < 195798282 then (if q < 195797464 then (q == 195797235) else (if q < 195797659 then (q == 195797464) else (q == 195797659))) else (if q < 195800040 then (q == 195798282) else (if q < 195800063 then (q == 195800040) else (q == 195800063))))) else (if q < 195809574 then (if q < 195805270 then (if q < 195803382 then (q == 195800964) else (if q < 195804925 then (q == 195803382) else (q == 195804925))) else (if q < 195806499 then (q == 195805270) else (if q < 195808890 then (q == 195806499) else (q == 195808890)))) else (if q < 195814806 then (if q < 195810584 then (q == 195809574) else (if q < 195811361 then (q == 195810584) else (q == 195811361))) else (if q < 195817448 then (q == 195814806) else (if q < 195824374 then (q == 195817448) else (q == 195824374)))))) else (if q < 195873269 then (if q < 195850683 then (if q < 195836856 then (if q < 195831058 then (q == 195829993) else (q == 195831058)) else (if q < 195847605 then (q == 195836856) else (if q < 195848528 then (q == 195847605) else (q == 195848528)))) else (if q < 195858775 then (if q < 195852157 then (q == 195850683) else (if q < 195854807 then (q == 195852157) else (q == 195854807))) else (if q < 195870345 then (q == 195858775) else (if q < 195871219 then (q == 195870345) else (q == 195871219))))) else (if q < 195886921 then (if q < 195882473 then (if q < 195878539 then (q == 195873269) else (if q < 195881079 then (q == 195878539) else (q == 195881079))) else (if q < 195884399 then (q == 195882473) else (if q < 195885806 then (q == 195884399) else (q == 195885806)))) else (if q < 195901064 then (if q < 195899687 then (q == 195886921) else (if q < 195900924 then (q == 195899687) else (q == 195900924))) else (if q < 195902998 then (q == 195901064) else (if q < 195912339 then (q == 195902998) else (q == 195912339)))))))) else (if q < 196051542 then (if q < 195961033 then (if q < 195947842 then (if q < 195931624 then (if q < 195915855 then (if q < 195915442 then (q == 195915185) else (q == 195915442)) else (if q < 195924467 then (q == 195915855) else (if q < 195929948 then (q == 195924467) else (q == 195929948)))) else (if q < 195947360 then (if q < 195943187 then (q == 195931624) else (if q < 195947309 then (q == 195943187) else (q == 195947309))) else (if q < 195947418 then (q == 195947360) else (if q < 195947647 then (q == 195947418) else (q == 195947647))))) else (if q < 195951147 then (if q < 195949646 then (if q < 195948465 then (q == 195947842) else (if q < 195948552 then (q == 195948465) else (q == 195948552))) else (if q < 195950246 then (q == 195949646) else (if q < 195950636 then (q == 195950246) else (q == 195950636)))) else (if q < 195959073 then (if q < 195953503 then (q == 195951147) else (if q < 195955108 then (q == 195953503) else (q == 195955108))) else (if q < 195959408 then (q == 195959073) else (if q < 195959603 then (q == 195959408) else (q == 195959603)))))) else (if q < 196006556 then (if q < 195980176 then (if q < 195967631 then (if q < 195961544 then (q == 195961033) else (q == 195961544)) else (if q < 195972006 then (q == 195967631) else (if q < 195974205 then (q == 195972006) else (q == 195974205)))) else (if q < 195997788 then (if q < 195994859 then (q == 195980176) else (if q < 195996978 then (q == 195994859) else (q == 195996978))) else (if q < 196003544 then (q == 195997788) else (if q < 196004990 then (q == 196003544) else (q == 196004990))))) else (if q < 196024316 then (if q < 196019231 then (if q < 196014319 then (q == 196006556) else (if q < 196015672 then (q == 196014319) else (q == 196015672))) else (if q < 196019320 then (q == 196019231) else (if q < 196023118 then (q == 196019320) else (q == 196023118)))) else (if q < 196042453 then (if q < 196025549 then (q == 196024316) else (if q < 196031262 then (q == 196025549) else (q == 196031262))) else (if q < 196045350 then (q == 196042453) else (if q < 196045581 then (q == 196045350) else (q == 196045581))))))) else (if q < 196100716 then (if q < 196072063 then (if q < 196062416 then (if q < 196058542 then (if q < 196053181 then (q == 196051542) else (q == 196053181)) else (if q < 196059693 then (q == 196058542) else (if q < 196060526 then (q == 196059693) else (q == 196060526)))) else (if q < 196071725 then (if q < 196065625 then (q == 196062416) else (if q < 196067699 then (q == 196065625) else (q == 196067699))) else (if q < 196071776 then (q == 196071725) else (if q < 196071834 then (q == 196071776) else (q == 196071834))))) else (if q < 196079524 then (if q < 196074662 then (if q < 196072258 then (q == 196072063) else (if q < 196072881 then (q == 196072258) else (q == 196072881))) else (if q < 196075355 then (q == 196074662) else (if q < 196075563 then (q == 196075355) else (q == 196075563)))) else (if q < 196092047 then (if q < 196083489 then (q == 196079524) else (if q < 196085960 then (q == 196083489) else (q == 196085960))) else (if q < 196093120 then (q == 196092047) else (if q < 196096541 then (q == 196093120) else (q == 196096541)))))) else (if q < 196144125 then (if q < 196122204 then (if q < 196109246 then (if q < 196104592 then (q == 196100716) else (q == 196104592)) else (if q < 196109591 then (q == 196109246) else (if q < 196121765 then (q == 196109591) else (q == 196121765)))) else (if q < 196135623 then (if q < 196128942 then (q == 196122204) else (if q < 196129406 then (q == 196128942) else (q == 196129406))) else (if q < 196136896 then (q == 196135623) else (if q < 196141148 then (q == 196136896) else (q == 196141148))))) else (if q < 196177597 then (if q < 196159009 then (if q < 196145042 then (q == 196144125) else (if q < 196155678 then (q == 196145042) else (q == 196155678))) else (if q < 196165988 then (q == 196159009) else (if q < 196173031 then (q == 196165988) else (q == 196173031)))) else (if q < 196186478 then (if q < 196178890 then (q == 196177597) else (if q < 196183918 then (q == 196178890) else (q == 196183918))) else (if q < 196187763 then (q == 196186478) else (if q < 196187860 then (q == 196187763) else (q == 196187860))))))))) else (if q < 196509647 then (if q < 196416261 then (if q < 196277984 then (if q < 196233045 then (if q < 196209502 then (if q < 196198111 then (if q < 196190377 then (q == 196190041) else (q == 196190377)) else (if q < 196202004 then (q == 196198111) else (if q < 196208725 then (q == 196202004) else (q == 196208725)))) else (if q < 196221855 then (if q < 196214936 then (q == 196209502) else (if q < 196220773 then (q == 196214936) else (q == 196220773))) else (if q < 196222779 then (q == 196221855) else (if q < 196230701 then (q == 196222779) else (q == 196230701))))) else (if q < 196266289 then (if q < 196239756 then (if q < 196234007 then (q == 196233045) else (if q < 196238634 then (q == 196234007) else (q == 196238634))) else (if q < 196265052 then (q == 196239756) else (if q < 196266078 then (q == 196265052) else (q == 196266078)))) else (if q < 196271525 then (if q < 196269458 then (q == 196266289) else (if q < 196270095 then (q == 196269458) else (q == 196270095))) else (if q < 196275680 then (q == 196271525) else (if q < 196277890 then (q == 196275680) else (q == 196277890)))))) else (if q < 196333141 then (if q < 196302543 then (if q < 196290947 then (if q < 196289089 then (q == 196277984) else (q == 196289089)) else (if q < 196291493 then (q == 196290947) else (if q < 196299058 then (q == 196291493) else (q == 196299058)))) else (if q < 196316171 then (if q < 196305478 then (q == 196302543) else (if q < 196315378 then (q == 196305478) else (q == 196315378))) else (if q < 196322935 then (q == 196316171) else (if q < 196326398 then (q == 196322935) else (q == 196326398))))) else (if q < 196380884 then (if q < 196346614 then (if q < 196341052 then (q == 196333141) else (if q < 196343281 then (q == 196341052) else (q == 196343281))) else (if q < 196353792 then (q == 196346614) else (if q < 196361935 then (q == 196353792) else (q == 196361935)))) else (if q < 196400235 then (if q < 196392517 then (q == 196380884) else (if q < 196394489 then (q == 196392517) else (q == 196394489))) else (if q < 196407818 then (q == 196400235) else (if q < 196408116 then (q == 196407818) else (q == 196408116))))))) else (if q < 196470270 then (if q < 196447183 then (if q < 196436548 then (if q < 196429605 then (if q < 196420244 then (q == 196416261) else (q == 196420244)) else (if q < 196432257 then (q == 196429605) else (if q < 196434640 then (q == 196432257) else (q == 196434640)))) else (if q < 196440667 then (if q < 196440005 then (q == 196436548) else (if q < 196440587 then (q == 196440005) else (q == 196440587))) else (if q < 196447074 then (q == 196440667) else (if q < 196447125 then (q == 196447074) else (q == 196447125))))) else (if q < 196454873 then (if q < 196448230 then (if q < 196447412 then (q == 196447183) else (if q < 196447607 then (q == 196447412) else (q == 196447607))) else (if q < 196450011 then (q == 196448230) else (if q < 196450912 then (q == 196450011) else (q == 196450912)))) else (if q < 196461309 then (if q < 196458838 then (q == 196454873) else (if q < 196461191 then (q == 196458838) else (q == 196461191))) else (if q < 196462785 then (q == 196461309) else (if q < 196467396 then (q == 196462785) else (q == 196467396)))))) else (if q < 196485190 then (if q < 196482304 then (if q < 196477266 then (if q < 196476480 then (q == 196470270) else (q == 196476480)) else (if q < 196479941 then (q == 196477266) else (if q < 196482253 then (q == 196479941) else (q == 196482253)))) else (if q < 196482786 then (if q < 196482362 then (q == 196482304) else (if q < 196482591 then (q == 196482362) else (q == 196482591))) else (if q < 196483409 then (q == 196482786) else (if q < 196484321 then (q == 196483409) else (q == 196484321))))) else (if q < 196497553 then (if q < 196493464 then (if q < 196486091 then (q == 196485190) else (if q < 196490052 then (q == 196486091) else (q == 196490052))) else (if q < 196494017 then (q == 196493464) else (if q < 196496488 then (q == 196494017) else (q == 196496488)))) else (if q < 196504755 then (if q < 196500988 then (q == 196497553) else (if q < 196502575 then (q == 196500988) else (q == 196502575))) else (if q < 196505300 then (q == 196504755) else (if q < 196507705 then (q == 196505300) else (q == 196507705)))))))) else (if q < 196736142 then (if q < 196588125 then (if q < 196537034 then (if q < 196524028 then (if q < 196515120 then (if q < 196513697 then (q == 196509647) else (q == 196513697)) else (if q < 196517341 then (q == 196515120) else (if q < 196517495 then (q == 196517341) else (q == 196517495)))) else (if q < 196532732 then (if q < 196527804 then (q == 196524028) else (if q < 196531027 then (q == 196527804) else (q == 196531027))) else (if q < 196534433 then (q == 196532732) else (if q < 196535458 then (q == 196534433) else (q == 196535458))))) else (if q < 196553225 then (if q < 196541915 then (if q < 196539934 then (q == 196537034) else (if q < 196540677 then (q == 196539934) else (q == 196540677))) else (if q < 196551263 then (q == 196541915) else (if q < 196552946 then (q == 196551263) else (q == 196552946)))) else (if q < 196566206 then (if q < 196563391 then (q == 196553225) else (if q < 196565390 then (q == 196563391) else (q == 196565390))) else (if q < 196582775 then (q == 196566206) else (if q < 196587031 then (q == 196582775) else (q == 196587031)))))) else (if q < 196649834 then (if q < 196617880 then (if q < 196600569 then (if q < 196598218 then (q == 196588125) else (q == 196598218)) else (if q < 196609356 then (q == 196600569) else (if q < 196615618 then (q == 196609356) else (q == 196615618)))) else (if q < 196644535 then (if q < 196626663 then (q == 196617880) else (if q < 196630000 then (q == 196626663) else (q == 196630000))) else (if q < 196644807 then (q == 196644535) else (if q < 196648378 then (q == 196644807) else (q == 196648378))))) else (if q < 196676033 then (if q < 196674667 then (if q < 196655597 then (q == 196649834) else (if q < 196659874 then (q == 196655597) else (q == 196659874))) else (if q < 196674796 then (q == 196674667) else (if q < 196675371 then (q == 196674796) else (q == 196675371)))) else (if q < 196708490 then (if q < 196679986 then (q == 196676033) else (if q < 196708089 then (q == 196679986) else (q == 196708089))) else (if q < 196727436 then (q == 196708490) else (if q < 196731361 then (q == 196727436) else (q == 196731361))))))) else (if q < 196833878 then (if q < 196801184 then (if q < 196762978 then (if q < 196751079 then (if q < 196743669 then (q == 196736142) else (q == 196743669)) else (if q < 196756181 then (q == 196751079) else (if q < 196762600 then (q == 196756181) else (q == 196762600)))) else (if q < 196776248 then (if q < 196769789 then (q == 196762978) else (if q < 196772450 then (q == 196769789) else (q == 196772450))) else (if q < 196791994 then (q == 196776248) else (if q < 196800807 then (q == 196791994) else (q == 196800807))))) else (if q < 196830941 then (if q < 196815936 then (if q < 196804122 then (q == 196801184) else (if q < 196814600 then (q == 196804122) else (q == 196814600))) else (if q < 196817562 then (q == 196815936) else (if q < 196817814 then (q == 196817562) else (q == 196817814)))) else (if q < 196831279 then (if q < 196830992 then (q == 196830941) else (if q < 196831050 then (q == 196830992) else (q == 196831050))) else (if q < 196831474 then (q == 196831279) else (if q < 196832097 then (q == 196831474) else (q == 196832097)))))) else (if q < 196863808 then (if q < 196845176 then (if q < 196836829 then (if q < 196834779 then (q == 196833878) else (q == 196834779)) else (if q < 196838740 then (q == 196836829) else (if q < 196842705 then (q == 196838740) else (q == 196842705)))) else (if q < 196851263 then (if q < 196848180 then (q == 196845176) else (if q < 196851115 then (q == 196848180) else (q == 196851115))) else (if q < 196853388 then (q == 196851263) else (if q < 196863071 then (q == 196853388) else (q == 196863071))))) else (if q < 196881770 then (if q < 196880649 then (if q < 196868681 then (q == 196863808) else (if q < 196879601 then (q == 196868681) else (q == 196879601))) else (if q < 196881052 then (q == 196880649) else (if q < 196881420 then (q == 196881052) else (q == 196881420)))) else (if q < 196888753 then (if q < 196882294 then (q == 196881770) else (if q < 196888622 then (q == 196882294) else (q == 196888622))) else (if q < 196891688 then (q == 196888753) else (if q < 196891729 then (q == 196891688) else (q == 196891729)))))))))))
private def positives : List ℕ := [195721663,196385275]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def lowFrozen : List ℕ := eval% lowValues 194529437 196898389
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def lowEq : lowValues 194529437 196898389=lowFrozen := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def classifiesLow : lowFrozen.all (fun q => positives.contains q || lowHit q)=true := by
  decide +kernel

private theorem no_extra (k q : ℕ) (lo : 194529437≤q) (hi : q<196898389) (hL : low q)
    (hH : ∃ a ∈ (List.range 51).sublistsLen k, ∃ b ∈ (List.range' 51 17).sublistsLen k,
      q = 156659319 + (a.map (fun i => v 50-v i)).sum + (b.map (fun i => v i-v 50)).sum)
    (safe : (outputs k (clipped ups k 0 40239070)).all (fun q => !lowHit q)=true) :
    q∈positives := by
  have point := (low_mem 194529437 196898389 q (by decide)).mpr ⟨⟨lo,hi⟩,hL⟩
  rw [lowEq] at point
  have recorded := List.all_eq_true.mp classifiesLow q point
  have seen := in_outputs k q lo hi hH
  have misses := List.all_eq_true.mp safe q seen
  cases bit : lowHit q with
  | false =>
    apply List.contains_iff_mem.mp
    simpa only [bit,Bool.or_false] using recorded
  | true => simp [bit] at misses


private def u3part0 : List ℕ := [40102431,33799001,38654514,32351084,39873970,37906979,31603549,27621037,39576564,38564176,36597185,30293755,38829029,37816641,35849650,29546220,25563708,39464921,37381112,36368724,34401733,28098303,24115791,23368256,39923588,38920455,37908067,35941076,29637646,38172920,37160532,35193541,28890111,24907599,38808812,36725003,35712615,33745624,27442194]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part0 : (outputs 3 u3part0).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part1 : List ℕ := [23459682,22712147,36751483,34667674,33655286,31688295,25384865,21402353]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part1 : (outputs 3 u3part1).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part2 : List ℕ := [20654818,19206901,40008230,38041239,39121915,37038106,36025718,34058727,27755297,38374380,36290571,35278183,33311192,27007762]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part2 : (outputs 3 u3part2).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part3 : List ℕ := [23025250,36926463,34842654,33830266,31863275,25559845,21577333,20829798,34869134]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part3 : (outputs 3 u3part3).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part4 : List ℕ := [32785325,31772937,29805946,23502516,19520004]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part4 : (outputs 3 u3part4).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part5 : List ℕ := [18772469,17324552,34213025,32129216,31116828,29149837]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part5 : (outputs 3 u3part5).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part6 : List ℕ := [22846407,18863895]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part6 : (outputs 3 u3part6).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part7 : List ℕ := [18116360,16668443]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part7 : (outputs 3 u3part7).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part8 : List ℕ := [14611114,39262784,38250396,36283405,37364081,35280272,34267884,32300893,25997463,36616546,34532737,33520349,31553358,25249928]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part8 : (outputs 3 u3part8).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part9 : List ℕ := [21267416,35168629,33084820,32072432,30105441,23802011,19819499]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part9 : (outputs 3 u3part9).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part10 : List ℕ := [19071964,33111300,31027491,30015103,28048112,21744682]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part10 : (outputs 3 u3part10).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part11 : List ℕ := [17762170,17014635]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part11 : (outputs 3 u3part11).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part12 : List ℕ := [15566718,32455191,30371382,29358994,27392003]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part12 : (outputs 3 u3part12).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part13 : List ℕ := [21088573,17106061]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part13 : (outputs 3 u3part13).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part14 : List ℕ := [16358526]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part14 : (outputs 3 u3part14).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part15 : List ℕ := [14910609]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part15 : (outputs 3 u3part15).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part16 : List ℕ := [12853280,38512732,30572842,28489033]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part16 : (outputs 3 u3part16).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part17 : List ℕ := [27476645,25509654,19206224]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part17 : (outputs 3 u3part17).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part18 : List ℕ := [15223712]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part18 : (outputs 3 u3part18).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part19 : List ℕ := [14476177]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part19 : (outputs 3 u3part19).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part20 : List ℕ := [13028260]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part20 : (outputs 3 u3part20).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part21 : List ℕ := [10970931]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part21 : (outputs 3 u3part21).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part22 : List ℕ := [10314822]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part22 : (outputs 3 u3part22).all (fun q => !lowHit q)=true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def upperEq3 : clipped ups 3 0 40239070 = u3part0 ++ (u3part1 ++ (u3part2 ++ (u3part3 ++ (u3part4 ++ (u3part5 ++ (u3part6 ++ (u3part7 ++ (u3part8 ++ (u3part9 ++ (u3part10 ++ (u3part11 ++ (u3part12 ++ (u3part13 ++ (u3part14 ++ (u3part15 ++ (u3part16 ++ (u3part17 ++ (u3part18 ++ (u3part19 ++ (u3part20 ++ (u3part21 ++ (u3part22)))))))))))))))))))))) := by
  decide +kernel

private theorem finalSafe3 : (outputs 3 (clipped ups 3 0 40239070)).all
    (fun q => !lowHit q)=true := by
  rw [upperEq3]
  simp only [outputs_append,List.all_append,clean3part0, clean3part1, clean3part2, clean3part3, clean3part4, clean3part5, clean3part6, clean3part7, clean3part8, clean3part9, clean3part10, clean3part11, clean3part12, clean3part13, clean3part14, clean3part15, clean3part16, clean3part17, clean3part18, clean3part19, clean3part20, clean3part21, clean3part22,Bool.and_self]

set_option maxRecDepth 10000 in
private theorem result : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro q lo hi low k lower upper high
  have rank : k=3 := by omega
  subst k
  exact no_extra 3 q lo hi low high finalSafe3

end Sparse148Arithmetic

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := Sparse148Arithmetic.result
