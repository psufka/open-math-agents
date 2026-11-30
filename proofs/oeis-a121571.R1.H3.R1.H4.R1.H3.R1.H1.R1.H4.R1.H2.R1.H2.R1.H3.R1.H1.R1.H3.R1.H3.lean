import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
    (clipped downs k (198602359-(156659319+u)) (202762739-(156659319+u))).map (fun d => 156659319+d+u))

private theorem in_outputs (k q : ℕ) (lo : 198602359≤q) (hi : q<202762739)
    (h : ∃ a ∈ (List.range 51).sublistsLen k, ∃ b ∈ (List.range' 51 17).sublistsLen k,
      q = 156659319 + (a.map (fun i => v 50-v i)).sum + (b.map (fun i => v i-v 50)).sum) :
    q∈outputs k (clipped ups k 0 46103420) := by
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

private def lowHit (q : ℕ) : Bool := (if q < 200347522 then (if q < 199485164 then (if q < 198963631 then (if q < 198765673 then (if q < 198680224 then (if q < 198647357 then (if q < 198613739 then (if q < 198612031 then (if q < 198605050 then (if q < 198604948 then (q == 198603270) else (q == 198604948)) else (if q < 198610615 then (q == 198605050) else (if q < 198611980 then (q == 198610615) else (q == 198611980)))) else (if q < 198612513 then (if q < 198612089 then (q == 198612031) else (if q < 198612318 then (q == 198612089) else (q == 198612318))) else (if q < 198613136 then (q == 198612513) else (if q < 198613254 then (q == 198613136) else (q == 198613254))))) else (if q < 198623744 then (if q < 198615818 then (if q < 198614917 then (q == 198613739) else (q == 198614917)) else (if q < 198619779 then (q == 198615818) else (if q < 198621353 then (q == 198619779) else (q == 198621353)))) else (if q < 198632302 then (if q < 198626215 then (q == 198623744) else (if q < 198631220 then (q == 198626215) else (q == 198631220))) else (if q < 198637554 then (q == 198632302) else (if q < 198644847 then (q == 198637554) else (q == 198644847)))))) else (if q < 198654581 then (if q < 198648169 then (if q < 198647466 then (if q < 198647408 then (q == 198647357) else (q == 198647408)) else (if q < 198647695 then (q == 198647466) else (if q < 198647890 then (q == 198647695) else (q == 198647890)))) else (if q < 198650294 then (if q < 198648433 then (q == 198648169) else (if q < 198648513 then (q == 198648433) else (q == 198648513))) else (if q < 198651195 then (q == 198650294) else (if q < 198653139 then (q == 198651195) else (q == 198653139))))) else (if q < 198662073 then (if q < 198659121 then (if q < 198655156 then (q == 198654581) else (if q < 198658237 then (q == 198655156) else (q == 198658237))) else (if q < 198660487 then (q == 198659121) else (if q < 198661592 then (q == 198660487) else (q == 198661592)))) else (if q < 198666381 then (if q < 198662459 then (q == 198662073) else (if q < 198665583 then (q == 198662459) else (q == 198665583))) else (if q < 198667679 then (q == 198666381) else (if q < 198669661 then (q == 198667679) else (q == 198669661))))))) else (if q < 198724669 then (if q < 198705038 then (if q < 198694192 then (if q < 198690032 then (if q < 198688980 then (q == 198680224) else (q == 198688980)) else (if q < 198690387 then (q == 198690032) else (if q < 198690621 then (q == 198690387) else (q == 198690621)))) else (if q < 198697836 then (if q < 198695059 then (q == 198694192) else (if q < 198695933 then (q == 198695059) else (q == 198695933))) else (if q < 198702954 then (q == 198697836) else (if q < 198704681 then (q == 198702954) else (q == 198704681))))) else (if q < 198717175 then (if q < 198712685 then (if q < 198709549 then (q == 198705038) else (q == 198709549)) else (if q < 198712882 then (q == 198712685) else (if q < 198717031 then (q == 198712882) else (q == 198717031)))) else (if q < 198724300 then (if q < 198717852 then (q == 198717175) else (if q < 198717914 then (q == 198717852) else (q == 198717914))) else (if q < 198724560 then (q == 198724300) else (if q < 198724611 then (q == 198724560) else (q == 198724611)))))) else (if q < 198738795 then (if q < 198728398 then (if q < 198725093 then (if q < 198724898 then (q == 198724669) else (q == 198724898)) else (if q < 198725716 then (q == 198725093) else (if q < 198727497 then (q == 198725716) else (q == 198727497)))) else (if q < 198732359 then (if q < 198730296 then (q == 198728398) else (if q < 198731310 then (q == 198730296) else (q == 198731310))) else (if q < 198732523 then (q == 198732359) else (if q < 198738415 then (q == 198732523) else (q == 198738415))))) else (if q < 198748197 then (if q < 198744882 then (if q < 198738942 then (q == 198738795) else (if q < 198741417 then (q == 198738942) else (q == 198741417))) else (if q < 198745000 then (q == 198744882) else (if q < 198745113 then (q == 198745000) else (q == 198745113)))) else (if q < 198753715 then (if q < 198748259 then (q == 198748197) else (if q < 198753229 then (q == 198748259) else (q == 198753229))) else (if q < 198757427 then (q == 198753715) else (if q < 198764119 then (q == 198757427) else (q == 198764119)))))))) else (if q < 198861161 then (if q < 198811907 then (if q < 198775039 then (if q < 198767087 then (if q < 198766605 then (if q < 198766554 then (q == 198765673) else (q == 198766554)) else (if q < 198766663 then (q == 198766605) else (if q < 198766892 then (q == 198766663) else (q == 198766892)))) else (if q < 198770392 then (if q < 198767710 then (q == 198767087) else (if q < 198769491 then (q == 198767710) else (q == 198769491))) else (if q < 198774262 then (q == 198770392) else (if q < 198774353 then (q == 198774262) else (q == 198774353))))) else (if q < 198799421 then (if q < 198780789 then (if q < 198778318 then (q == 198775039) else (q == 198778318)) else (if q < 198782241 then (q == 198780789) else (if q < 198786876 then (q == 198782241) else (q == 198786876)))) else (if q < 198808683 then (if q < 198804638 then (q == 198799421) else (if q < 198808513 then (q == 198804638) else (q == 198808513))) else (if q < 198809639 then (q == 198808683) else (if q < 198809713 then (q == 198809639) else (q == 198809713)))))) else (if q < 198846409 then (if q < 198828795 then (if q < 198822396 then (if q < 198817033 then (q == 198811907) else (q == 198817033)) else (if q < 198824235 then (q == 198822396) else (if q < 198825462 then (q == 198824235) else (q == 198825462)))) else (if q < 198834799 then (if q < 198830432 then (q == 198828795) else (if q < 198831549 then (q == 198830432) else (q == 198831549))) else (if q < 198842876 then (q == 198834799) else (if q < 198845090 then (q == 198842876) else (q == 198845090))))) else (if q < 198857918 then (if q < 198857759 then (if q < 198850507 then (q == 198846409) else (if q < 198855584 then (q == 198850507) else (q == 198855584))) else (if q < 198857810 then (q == 198857759) else (if q < 198857868 then (q == 198857810) else (q == 198857868)))) else (if q < 198858915 then (if q < 198858097 then (q == 198857918) else (if q < 198858292 then (q == 198858097) else (q == 198858292))) else (if q < 198860322 then (q == 198858915) else (if q < 198860696 then (q == 198860322) else (q == 198860696))))))) else (if q < 198911358 then (if q < 198884870 then (if q < 198869523 then (if q < 198862084 then (if q < 198861597 then (q == 198861161) else (q == 198861597)) else (if q < 198865558 then (q == 198862084) else (if q < 198867456 then (q == 198865558) else (q == 198867456)))) else (if q < 198873396 then (if q < 198871994 then (q == 198869523) else (if q < 198872426 then (q == 198871994) else (q == 198872426))) else (if q < 198878081 then (q == 198873396) else (if q < 198884616 then (q == 198878081) else (q == 198884616))))) else (if q < 198908546 then (if q < 198890626 then (if q < 198886842 then (q == 198884870) else (if q < 198888598 then (q == 198886842) else (q == 198888598))) else (if q < 198902317 then (q == 198890626) else (if q < 198908238 then (q == 198902317) else (q == 198908238)))) else (if q < 198911071 then (if q < 198908773 then (q == 198908546) else (if q < 198911020 then (q == 198908773) else (q == 198911020))) else (if q < 198911129 then (q == 198911071) else (if q < 198911226 then (q == 198911129) else (q == 198911226)))))) else (if q < 198928836 then (if q < 198915440 then (if q < 198912176 then (if q < 198911553 then (q == 198911358) else (q == 198911553)) else (if q < 198913957 then (q == 198912176) else (if q < 198914858 then (q == 198913957) else (q == 198914858)))) else (if q < 198922784 then (if q < 198918819 then (q == 198915440) else (if q < 198922293 then (q == 198918819) else (q == 198922293))) else (if q < 198925255 then (q == 198922784) else (if q < 198925874 then (q == 198925255) else (q == 198925874))))) else (if q < 198946880 then (if q < 198940617 then (if q < 198931342 then (q == 198928836) else (if q < 198935823 then (q == 198931342) else (q == 198935823))) else (if q < 198941712 then (q == 198940617) else (if q < 198943887 then (q == 198941712) else (q == 198943887)))) else (if q < 198958661 then (if q < 198949691 then (q == 198946880) else (if q < 198953416 then (q == 198949691) else (q == 198953416))) else (if q < 198961251 then (q == 198958661) else (if q < 198961499 then (q == 198961251) else (q == 198961499))))))))) else (if q < 199265969 then (if q < 199092499 then (if q < 199020041 then (if q < 198985976 then (if q < 198977946 then (if q < 198968701 then (if q < 198964287 then (q == 198963631) else (q == 198964287)) else (if q < 198968725 then (q == 198968701) else (if q < 198976075 then (q == 198968725) else (q == 198976075)))) else (if q < 198981049 then (if q < 198978619 then (q == 198977946) else (if q < 198980842 then (q == 198978619) else (q == 198980842))) else (if q < 198981219 then (q == 198981049) else (if q < 198983311 then (q == 198981219) else (q == 198983311))))) else (if q < 198997121 then (if q < 198992878 then (if q < 198988928 then (q == 198985976) else (q == 198988928)) else (if q < 198993711 then (q == 198992878) else (if q < 198994973 then (q == 198993711) else (q == 198994973)))) else (if q < 199016219 then (if q < 199000170 then (q == 198997121) else (if q < 199013798 then (q == 199000170) else (q == 199013798))) else (if q < 199016892 then (q == 199016219) else (if q < 199018916 then (q == 199016892) else (q == 199018916)))))) else (if q < 199056451 then (if q < 199037934 then (if q < 199025311 then (if q < 199024729 then (q == 199020041) else (q == 199024729)) else (if q < 199027970 then (q == 199025311) else (if q < 199029336 then (q == 199027970) else (q == 199029336)))) else (if q < 199041192 then (if q < 199038454 then (q == 199037934) else (if q < 199041023 then (q == 199038454) else (q == 199041023))) else (if q < 199046163 then (q == 199041192) else (if q < 199055492 then (q == 199046163) else (q == 199055492))))) else (if q < 199076535 then (if q < 199068579 then (if q < 199059349 then (q == 199056451) else (if q < 199060052 then (q == 199059349) else (q == 199060052))) else (if q < 199073302 then (q == 199068579) else (if q < 199074235 then (q == 199073302) else (q == 199074235)))) else (if q < 199080932 then (if q < 199080340 then (q == 199076535) else (if q < 199080448 then (q == 199080340) else (q == 199080448))) else (if q < 199085001 then (q == 199080932) else (if q < 199085232 then (q == 199085001) else (q == 199085232))))))) else (if q < 199219135 then (if q < 199160887 then (if q < 199119175 then (if q < 199093552 then (if q < 199093422 then (q == 199092499) else (q == 199093422)) else (if q < 199101053 then (q == 199093552) else (if q < 199108753 then (q == 199101053) else (q == 199108753)))) else (if q < 199135416 then (if q < 199121295 then (q == 199119175) else (if q < 199123504 then (q == 199121295) else (q == 199123504))) else (if q < 199137358 then (q == 199135416) else (if q < 199158135 then (q == 199137358) else (q == 199158135))))) else (if q < 199188117 then (if q < 199171721 then (if q < 199164900 then (q == 199160887) else (if q < 199171653 then (q == 199164900) else (q == 199171653))) else (if q < 199172436 then (q == 199171721) else (if q < 199186740 then (q == 199172436) else (q == 199186740)))) else (if q < 199194576 then (if q < 199188660 then (q == 199188117) else (if q < 199193512 then (q == 199188660) else (q == 199193512))) else (if q < 199200129 then (q == 199194576) else (if q < 199218677 then (q == 199200129) else (q == 199218677)))))) else (if q < 199252343 then (if q < 199242064 then (if q < 199226621 then (if q < 199221143 then (q == 199219135) else (q == 199221143)) else (if q < 199235506 then (q == 199226621) else (if q < 199236699 then (q == 199235506) else (q == 199236699)))) else (if q < 199251843 then (if q < 199251734 then (q == 199242064) else (if q < 199251785 then (q == 199251734) else (q == 199251785))) else (if q < 199252072 then (q == 199251843) else (if q < 199252267 then (q == 199252072) else (q == 199252267))))) else (if q < 199262382 then (if q < 199255572 then (if q < 199252890 then (q == 199252343) else (if q < 199254671 then (q == 199252890) else (q == 199254671))) else (if q < 199259533 then (q == 199255572) else (if q < 199262331 then (q == 199259533) else (q == 199262331)))) else (if q < 199263487 then (if q < 199262669 then (q == 199262382) else (if q < 199262864 then (q == 199262669) else (q == 199262864))) else (if q < 199263498 then (q == 199263487) else (if q < 199265268 then (q == 199263498) else (q == 199265268)))))))) else (if q < 199406634 then (if q < 199318976 then (if q < 199295198 then (if q < 199276566 then (if q < 199270130 then (if q < 199266169 then (q == 199265969) else (q == 199266169)) else (if q < 199272056 then (q == 199270130) else (if q < 199274095 then (q == 199272056) else (q == 199274095)))) else (if q < 199282653 then (if q < 199279882 then (q == 199276566) else (if q < 199279998 then (q == 199279882) else (q == 199279998))) else (if q < 199284601 then (q == 199282653) else (if q < 199291334 then (q == 199284601) else (q == 199291334))))) else (if q < 199306284 then (if q < 199298201 then (if q < 199296781 then (q == 199295198) else (q == 199296781)) else (if q < 199302213 then (q == 199298201) else (if q < 199302902 then (q == 199302213) else (q == 199302902)))) else (if q < 199312533 then (if q < 199309415 then (q == 199306284) else (if q < 199310171 then (q == 199309415) else (q == 199310171))) else (if q < 199312709 then (q == 199312533) else (if q < 199312810 then (q == 199312709) else (q == 199312810)))))) else (if q < 199368203 then (if q < 199339093 then (if q < 199323002 then (if q < 199320012 then (q == 199318976) else (q == 199320012)) else (if q < 199326711 then (q == 199323002) else (if q < 199335687 then (q == 199326711) else (q == 199335687)))) else (if q < 199357606 then (if q < 199340107 then (q == 199339093) else (if q < 199344595 then (q == 199340107) else (q == 199344595))) else (if q < 199362486 then (q == 199357606) else (if q < 199363233 then (q == 199362486) else (q == 199363233))))) else (if q < 199403914 then (if q < 199388363 then (if q < 199370050 then (q == 199368203) else (if q < 199379972 then (q == 199370050) else (q == 199379972))) else (if q < 199396694 then (q == 199388363) else (if q < 199400226 then (q == 199396694) else (q == 199400226)))) else (if q < 199405587 then (if q < 199405478 then (q == 199403914) else (if q < 199405529 then (q == 199405478) else (q == 199405529))) else (if q < 199405816 then (q == 199405587) else (if q < 199406011 then (q == 199405816) else (q == 199406011))))))) else (if q < 199452654 then (if q < 199422676 then (if q < 199415407 then (if q < 199409316 then (if q < 199408415 then (q == 199406634) else (q == 199408415)) else (if q < 199413277 then (q == 199409316) else (if q < 199414016 then (q == 199413277) else (q == 199414016)))) else (if q < 199420228 then (if q < 199417242 then (q == 199415407) else (if q < 199419713 then (q == 199417242) else (q == 199419713))) else (if q < 199421527 then (q == 199420228) else (if q < 199421656 then (q == 199421527) else (q == 199421656))))) else (if q < 199438345 then (if q < 199425800 then (if q < 199423542 then (q == 199422676) else (if q < 199424613 then (q == 199423542) else (q == 199424613))) else (if q < 199434994 then (q == 199425800) else (if q < 199438156 then (q == 199434994) else (q == 199438156)))) else (if q < 199449467 then (if q < 199441003 then (q == 199438345) else (if q < 199447955 then (q == 199441003) else (q == 199447955))) else (if q < 199449989 then (q == 199449467) else (if q < 199452603 then (q == 199449989) else (q == 199452603)))))) else (if q < 199460402 then (if q < 199454494 then (if q < 199452941 then (if q < 199452712 then (q == 199452654) else (q == 199452712)) else (if q < 199453136 then (q == 199452941) else (if q < 199453759 then (q == 199453136) else (q == 199453759)))) else (if q < 199456441 then (if q < 199455540 then (q == 199454494) else (if q < 199455957 then (q == 199455540) else (q == 199455957))) else (if q < 199457175 then (q == 199456441) else (if q < 199460064 then (q == 199457175) else (q == 199460064))))) else (if q < 199475426 then (if q < 199466838 then (if q < 199463159 then (q == 199460402) else (if q < 199464367 then (q == 199463159) else (q == 199464367))) else (if q < 199470028 then (q == 199466838) else (if q < 199472925 then (q == 199470028) else (q == 199472925)))) else (if q < 199478743 then (if q < 199477430 then (q == 199475426) else (if q < 199478505 then (q == 199477430) else (q == 199478505))) else (if q < 199480058 then (q == 199478743) else (if q < 199484904 then (q == 199480058) else (q == 199484904)))))))))) else (if q < 199931088 then (if q < 199733816 then (if q < 199646929 then (if q < 199561747 then (if q < 199514697 then (if q < 199502000 then (if q < 199488279 then (if q < 199485470 then (q == 199485164) else (q == 199485470)) else (if q < 199489431 then (q == 199488279) else (if q < 199499169 then (q == 199489431) else (q == 199499169)))) else (if q < 199510284 then (if q < 199503082 then (q == 199502000) else (if q < 199506380 then (q == 199503082) else (q == 199506380))) else (if q < 199511350 then (q == 199510284) else (if q < 199513150 then (q == 199511350) else (q == 199513150))))) else (if q < 199536556 then (if q < 199520157 then (if q < 199515934 then (q == 199514697) else (q == 199515934)) else (if q < 199523747 then (q == 199520157) else (if q < 199523794 then (q == 199523747) else (q == 199523794)))) else (if q < 199555220 then (if q < 199539287 then (q == 199536556) else (if q < 199552105 then (q == 199539287) else (q == 199552105))) else (if q < 199558475 then (q == 199555220) else (if q < 199560460 then (q == 199558475) else (q == 199560460)))))) else (if q < 199603211 then (if q < 199574799 then (if q < 199566934 then (if q < 199565037 then (q == 199561747) else (q == 199565037)) else (if q < 199567760 then (q == 199566934) else (if q < 199570919 then (q == 199567760) else (q == 199570919)))) else (if q < 199584532 then (if q < 199576043 then (q == 199574799) else (if q < 199576225 then (q == 199576043) else (q == 199576225))) else (if q < 199590374 then (q == 199584532) else (if q < 199601787 then (q == 199590374) else (q == 199601787))))) else (if q < 199646260 then (if q < 199614885 then (if q < 199605844 then (q == 199603211) else (if q < 199613915 then (q == 199605844) else (q == 199613915))) else (if q < 199620596 then (q == 199614885) else (if q < 199646209 then (q == 199620596) else (q == 199646209)))) else (if q < 199646742 then (if q < 199646318 then (q == 199646260) else (if q < 199646547 then (q == 199646318) else (q == 199646547))) else (if q < 199646820 then (q == 199646742) else (if q < 199646871 then (q == 199646820) else (q == 199646871))))))) else (if q < 199666894 then (if q < 199651792 then (if q < 199648987 then (if q < 199647353 then (if q < 199647158 then (q == 199646929) else (q == 199647158)) else (if q < 199647365 then (q == 199647353) else (if q < 199647976 then (q == 199647365) else (q == 199647976)))) else (if q < 199650047 then (if q < 199649146 then (q == 199648987) else (if q < 199649757 then (q == 199649146) else (q == 199649757))) else (if q < 199650336 then (q == 199650047) else (if q < 199650658 then (q == 199650336) else (q == 199650658))))) else (if q < 199657973 then (if q < 199654619 then (if q < 199654008 then (q == 199651792) else (q == 199654008)) else (if q < 199655447 then (q == 199654619) else (if q < 199657463 then (q == 199655447) else (q == 199657463)))) else (if q < 199660444 then (if q < 199658584 then (q == 199657973) else (if q < 199658761 then (q == 199658584) else (q == 199658761))) else (if q < 199661055 then (q == 199660444) else (if q < 199666531 then (q == 199661055) else (q == 199666531)))))) else (if q < 199695906 then (if q < 199685309 then (if q < 199679076 then (if q < 199667142 then (q == 199666894) else (q == 199667142)) else (if q < 199679570 then (q == 199679076) else (if q < 199679687 then (q == 199679570) else (q == 199679687)))) else (if q < 199687882 then (if q < 199686924 then (q == 199685309) else (if q < 199687304 then (q == 199686924) else (q == 199687304))) else (if q < 199693747 then (q == 199687882) else (if q < 199694415 then (q == 199693747) else (q == 199694415))))) else (if q < 199719372 then (if q < 199703890 then (if q < 199696688 then (q == 199695906) else (if q < 199697299 then (q == 199696688) else (q == 199697299))) else (if q < 199704501 then (q == 199703890) else (if q < 199714019 then (q == 199704501) else (q == 199714019)))) else (if q < 199730162 then (if q < 199720686 then (q == 199719372) else (if q < 199723061 then (q == 199720686) else (q == 199723061))) else (if q < 199730773 then (q == 199730162) else (if q < 199731283 then (q == 199730773) else (q == 199731283)))))))) else (if q < 199803986 then (if q < 199748362 then (if q < 199734972 then (if q < 199734178 then (if q < 199733925 then (if q < 199733867 then (q == 199733816) else (q == 199733867)) else (if q < 199734127 then (q == 199733925) else (if q < 199734154 then (q == 199734127) else (q == 199734154)))) else (if q < 199734349 then (if q < 199734179 then (q == 199734178) else (if q < 199734236 then (q == 199734179) else (q == 199734236))) else (if q < 199734465 then (q == 199734349) else (if q < 199734660 then (q == 199734465) else (q == 199734660))))) else (if q < 199737965 then (if q < 199736753 then (if q < 199735283 then (q == 199734972) else (q == 199735283)) else (if q < 199737064 then (q == 199736753) else (if q < 199737654 then (q == 199737064) else (q == 199737654)))) else (if q < 199745891 then (if q < 199741615 then (q == 199737965) else (if q < 199741926 then (q == 199741615) else (q == 199741926))) else (if q < 199747111 then (q == 199745891) else (if q < 199748051 then (q == 199747111) else (q == 199748051)))))) else (if q < 199776282 then (if q < 199764525 then (if q < 199752692 then (if q < 199752081 then (q == 199748362) else (q == 199752081)) else (if q < 199754138 then (q == 199752692) else (if q < 199754449 then (q == 199754138) else (q == 199754449)))) else (if q < 199766994 then (if q < 199765136 then (q == 199764525) else (if q < 199766683 then (q == 199765136) else (q == 199766683))) else (if q < 199772230 then (q == 199766994) else (if q < 199774340 then (q == 199772230) else (q == 199774340))))) else (if q < 199791808 then (if q < 199784606 then (if q < 199780772 then (q == 199776282) else (if q < 199784295 then (q == 199780772) else (q == 199784295))) else (if q < 199788041 then (q == 199784606) else (if q < 199791497 then (q == 199788041) else (q == 199791497)))) else (if q < 199799429 then (if q < 199796193 then (q == 199791808) else (if q < 199797889 then (q == 199796193) else (q == 199797889))) else (if q < 199802870 then (q == 199799429) else (if q < 199803040 then (q == 199802870) else (q == 199803040))))))) else (if q < 199868338 then (if q < 199839053 then (if q < 199809102 then (if q < 199808321 then (if q < 199804548 then (q == 199803986) else (q == 199804548)) else (if q < 199808486 then (q == 199808321) else (if q < 199808491 then (q == 199808486) else (q == 199808491)))) else (if q < 199821465 then (if q < 199817769 then (q == 199809102) else (if q < 199818080 then (q == 199817769) else (q == 199818080))) else (if q < 199827558 then (q == 199821465) else (if q < 199834718 then (q == 199827558) else (q == 199834718))))) else (if q < 199849580 then (if q < 199839999 then (if q < 199839688 then (q == 199839053) else (if q < 199839883 then (q == 199839688) else (q == 199839883))) else (if q < 199843942 then (q == 199839999) else (if q < 199844553 then (q == 199843942) else (q == 199844553)))) else (if q < 199852443 then (if q < 199850480 then (q == 199849580) else (if q < 199852132 then (q == 199850480) else (q == 199852132))) else (if q < 199861034 then (q == 199852443) else (if q < 199863395 then (q == 199861034) else (q == 199863395)))))) else (if q < 199918242 then (if q < 199896409 then (if q < 199878350 then (if q < 199874430 then (q == 199868338) else (q == 199874430)) else (if q < 199886178 then (q == 199878350) else (if q < 199896098 then (q == 199886178) else (q == 199896098)))) else (if q < 199908236 then (if q < 199896793 then (q == 199896409) else (if q < 199907625 then (q == 199896793) else (q == 199907625))) else (if q < 199910797 then (q == 199908236) else (if q < 199917053 then (q == 199910797) else (q == 199917053))))) else (if q < 199921179 then (if q < 199918580 then (if q < 199918293 then (q == 199918242) else (if q < 199918351 then (q == 199918293) else (q == 199918351))) else (if q < 199918775 then (q == 199918580) else (if q < 199919398 then (q == 199918775) else (q == 199919398)))) else (if q < 199925825 then (if q < 199921555 then (q == 199921179) else (if q < 199922080 then (q == 199921555) else (q == 199922080))) else (if q < 199926041 then (q == 199925825) else (if q < 199930006 then (q == 199926041) else (q == 199930006))))))))) else (if q < 200167702 then (if q < 200063301 then (if q < 200010311 then (if q < 199968721 then (if q < 199939551 then (if q < 199931860 then (if q < 199931549 then (q == 199931088) else (q == 199931549)) else (if q < 199932477 then (q == 199931860) else (if q < 199938564 then (q == 199932477) else (q == 199938564)))) else (if q < 199951633 then (if q < 199941685 then (q == 199939551) else (if q < 199951109 then (q == 199941685) else (q == 199951109))) else (if q < 199960103 then (q == 199951633) else (if q < 199961849 then (q == 199960103) else (q == 199961849))))) else (if q < 199995232 then (if q < 199982656 then (if q < 199975923 then (q == 199968721) else (q == 199975923)) else (if q < 199993627 then (q == 199982656) else (if q < 199994946 then (q == 199993627) else (q == 199994946)))) else (if q < 200000930 then (if q < 199995543 then (q == 199995232) else (if q < 199998758 then (q == 199995543) else (q == 199998758))) else (if q < 200002195 then (q == 200000930) else (if q < 200009074 then (q == 200002195) else (q == 200009074)))))) else (if q < 200052669 then (if q < 200024114 then (if q < 200015682 then (if q < 200015071 then (q == 200010311) else (q == 200015071)) else (if q < 200017157 then (q == 200015682) else (if q < 200017190 then (q == 200017157) else (q == 200017190)))) else (if q < 200040752 then (if q < 200026574 then (q == 200024114) else (if q < 200036558 then (q == 200026574) else (q == 200036558))) else (if q < 200047161 then (q == 200040752) else (if q < 200047710 then (q == 200047161) else (q == 200047710))))) else (if q < 200054770 then (if q < 200054288 then (if q < 200053580 then (q == 200052669) else (if q < 200054237 then (q == 200053580) else (q == 200054237))) else (if q < 200054346 then (q == 200054288) else (if q < 200054575 then (q == 200054346) else (q == 200054575)))) else (if q < 200058075 then (if q < 200055393 then (q == 200054770) else (if q < 200057174 then (q == 200055393) else (q == 200057174))) else (if q < 200062036 then (q == 200058075) else (if q < 200062744 then (q == 200062036) else (q == 200062744))))))) else (if q < 200104716 then (if q < 200081680 then (if q < 200074559 then (if q < 200068472 then (if q < 200066001 then (q == 200063301) else (q == 200066001)) else (if q < 200070420 then (q == 200068472) else (if q < 200071749 then (q == 200070420) else (q == 200071749)))) else (if q < 200079784 then (if q < 200074723 then (q == 200074559) else (if q < 200077765 then (q == 200074723) else (q == 200077765))) else (if q < 200080395 then (q == 200079784) else (if q < 200080524 then (q == 200080395) else (q == 200080524))))) else (if q < 200102914 then (if q < 200097389 then (if q < 200084832 then (q == 200081680) else (if q < 200087104 then (q == 200084832) else (q == 200087104))) else (if q < 200102678 then (q == 200097389) else (if q < 200102863 then (q == 200102678) else (q == 200102863)))) else (if q < 200103201 then (if q < 200102972 then (q == 200102914) else (if q < 200102989 then (q == 200102972) else (q == 200102989))) else (if q < 200103396 then (q == 200103201) else (if q < 200104019 then (q == 200103396) else (q == 200104019)))))) else (if q < 200123185 then (if q < 200114627 then (if q < 200106701 then (if q < 200105800 then (q == 200104716) else (q == 200105800)) else (if q < 200110662 then (q == 200106701) else (if q < 200111918 then (q == 200110662) else (q == 200111918)))) else (if q < 200115975 then (if q < 200115161 then (q == 200114627) else (if q < 200115772 then (q == 200115161) else (q == 200115772))) else (if q < 200117098 then (q == 200115975) else (if q < 200120760 then (q == 200117098) else (q == 200120760))))) else (if q < 200153342 then (if q < 200138093 then (if q < 200131957 then (q == 200123185) else (if q < 200135730 then (q == 200131957) else (q == 200135730))) else (if q < 200138190 then (q == 200138093) else (if q < 200151840 then (q == 200138190) else (q == 200151840)))) else (if q < 200160544 then (if q < 200157248 then (q == 200153342) else (if q < 200160109 then (q == 200157248) else (q == 200160109))) else (if q < 200164794 then (q == 200160544) else (if q < 200167391 then (q == 200164794) else (q == 200167391)))))))) else (if q < 200246315 then (if q < 200216323 then (if q < 200203079 then (if q < 200186816 then (if q < 200175806 then (if q < 200172553 then (q == 200167702) else (q == 200172553)) else (if q < 200179335 then (q == 200175806) else (if q < 200179658 then (q == 200179335) else (q == 200179658)))) else (if q < 200192975 then (if q < 200190516 then (q == 200186816) else (if q < 200192364 then (q == 200190516) else (q == 200192364))) else (if q < 200197785 then (q == 200192975) else (if q < 200202768 then (q == 200197785) else (q == 200202768))))) else (if q < 200208862 then (if q < 200208575 then (if q < 200208524 then (q == 200203079) else (q == 200208524)) else (if q < 200208633 then (q == 200208575) else (if q < 200208735 then (q == 200208633) else (q == 200208735)))) else (if q < 200211461 then (if q < 200209057 then (q == 200208862) else (if q < 200209680 then (q == 200209057) else (q == 200209680))) else (if q < 200212362 then (q == 200211461) else (if q < 200214514 then (q == 200212362) else (q == 200214514)))))) else (if q < 200232418 then (if q < 200224906 then (if q < 200220288 then (if q < 200216519 then (q == 200216323) else (q == 200216519)) else (if q < 200221179 then (q == 200220288) else (if q < 200222759 then (q == 200221179) else (q == 200222759)))) else (if q < 200232080 then (if q < 200227214 then (q == 200224906) else (if q < 200228846 then (q == 200227214) else (q == 200228846))) else (if q < 200232131 then (q == 200232080) else (if q < 200232189 then (q == 200232131) else (q == 200232189))))) else (if q < 200235918 then (if q < 200234358 then (if q < 200232613 then (q == 200232418) else (if q < 200233236 then (q == 200232613) else (q == 200233236))) else (if q < 200234969 then (q == 200234358) else (if q < 200235017 then (q == 200234969) else (q == 200235017)))) else (if q < 200241409 then (if q < 200239879 then (q == 200235918) else (if q < 200241391 then (q == 200239879) else (q == 200241391))) else (if q < 200243844 then (q == 200241409) else (if q < 200245010 then (q == 200243844) else (q == 200245010))))))) else (if q < 200304159 then (if q < 200269064 then (if q < 200260402 then (if q < 200252402 then (if q < 200251970 then (q == 200246315) else (q == 200251970)) else (if q < 200255801 then (q == 200252402) else (if q < 200259003 then (q == 200255801) else (q == 200259003)))) else (if q < 200265145 then (if q < 200261368 then (q == 200260402) else (if q < 200264947 then (q == 200261368) else (q == 200264947))) else (if q < 200266205 then (q == 200265145) else (if q < 200267827 then (q == 200266205) else (q == 200267827))))) else (if q < 200289761 then (if q < 200282418 then (if q < 200269129 then (q == 200269064) else (if q < 200280282 then (q == 200269129) else (q == 200280282))) else (if q < 200282559 then (q == 200282418) else (if q < 200287104 then (q == 200282559) else (q == 200287104)))) else (if q < 200292477 then (if q < 200291879 then (q == 200289761) else (if q < 200292386 then (q == 200291879) else (q == 200292386))) else (if q < 200297247 then (q == 200292477) else (if q < 200300596 then (q == 200297247) else (q == 200300596)))))) else (if q < 200332982 then (if q < 200321965 then (if q < 200314396 then (if q < 200309169 then (q == 200304159) else (q == 200309169)) else (if q < 200315653 then (q == 200314396) else (if q < 200316033 then (q == 200315653) else (q == 200316033)))) else (if q < 200326174 then (if q < 200322276 then (q == 200321965) else (if q < 200325563 then (q == 200322276) else (q == 200325563))) else (if q < 200326840 then (q == 200326174) else (if q < 200329173 then (q == 200326840) else (q == 200329173))))) else (if q < 200344585 then (if q < 200337952 then (if q < 200335569 then (q == 200332982) else (if q < 200335660 then (q == 200335569) else (q == 200335660))) else (if q < 200341889 then (q == 200337952) else (if q < 200343967 then (q == 200341889) else (q == 200343967)))) else (if q < 200344923 then (if q < 200344636 then (q == 200344585) else (if q < 200344694 then (q == 200344636) else (q == 200344694))) else (if q < 200345118 then (q == 200344923) else (if q < 200345741 then (q == 200345118) else (q == 200345741))))))))))) else (if q < 201677232 then (if q < 200898566 then (if q < 200563202 then (if q < 200468979 then (if q < 200426901 then (if q < 200377452 then (if q < 200352384 then (if q < 200349322 then (if q < 200348423 then (q == 200347522) else (q == 200348423)) else (if q < 200350396 then (q == 200349322) else (if q < 200351817 then (q == 200350396) else (q == 200351817)))) else (if q < 200364279 then (if q < 200356349 then (q == 200352384) else (if q < 200358820 then (q == 200356349) else (q == 200358820))) else (if q < 200364907 then (q == 200364279) else (if q < 200370806 then (q == 200364907) else (q == 200370806))))) else (if q < 200402266 then (if q < 200387194 then (if q < 200378824 then (q == 200377452) else (q == 200378824)) else (if q < 200394362 then (q == 200387194) else (if q < 200395064 then (q == 200394362) else (q == 200395064)))) else (if q < 200413170 then (if q < 200406257 then (q == 200402266) else (if q < 200410593 then (q == 200406257) else (q == 200410593))) else (if q < 200413481 then (q == 200413170) else (if q < 200423099 then (q == 200413481) else (q == 200423099)))))) else (if q < 200465042 then (if q < 200450457 then (if q < 200429813 then (if q < 200428538 then (q == 200426901) else (q == 200428538)) else (if q < 200442415 then (q == 200429813) else (if q < 200445487 then (q == 200442415) else (q == 200445487)))) else (if q < 200462901 then (if q < 200457632 then (q == 200450457) else (if q < 200462413 then (q == 200457632) else (q == 200462413))) else (if q < 200464397 then (q == 200462901) else (if q < 200464991 then (q == 200464397) else (q == 200464991))))) else (if q < 200466833 then (if q < 200465524 then (if q < 200465100 then (q == 200465042) else (if q < 200465329 then (q == 200465100) else (q == 200465329))) else (if q < 200466147 then (q == 200465524) else (if q < 200466431 then (q == 200466147) else (q == 200466431)))) else (if q < 200468692 then (if q < 200467928 then (q == 200466833) else (if q < 200468641 then (q == 200467928) else (q == 200468641))) else (if q < 200468750 then (q == 200468692) else (if q < 200468829 then (q == 200468750) else (q == 200468829))))))) else (if q < 200503763 then (if q < 200479226 then (if q < 200471725 then (if q < 200469797 then (if q < 200469174 then (q == 200468979) else (q == 200469174)) else (if q < 200469940 then (q == 200469797) else (if q < 200471578 then (q == 200469940) else (q == 200471578)))) else (if q < 200476440 then (if q < 200472479 then (q == 200471725) else (if q < 200472790 then (q == 200472479) else (q == 200472790))) else (if q < 200476755 then (q == 200476440) else (if q < 200478807 then (q == 200476755) else (q == 200478807))))) else (if q < 200488963 then (if q < 200482876 then (if q < 200480405 then (q == 200479226) else (q == 200480405)) else (if q < 200485313 then (q == 200482876) else (if q < 200487812 then (q == 200485313) else (q == 200487812)))) else (if q < 200497304 then (if q < 200489404 then (q == 200488963) else (if q < 200490035 then (q == 200489404) else (q == 200490035))) else (if q < 200497858 then (q == 200497304) else (if q < 200501508 then (q == 200497858) else (q == 200501508)))))) else (if q < 200535717 then (if q < 200515470 then (if q < 200506867 then (if q < 200506391 then (q == 200503763) else (q == 200506391)) else (if q < 200507969 then (q == 200506867) else (if q < 200514388 then (q == 200507969) else (q == 200514388)))) else (if q < 200523189 then (if q < 200519120 then (q == 200515470) else (if q < 200522672 then (q == 200519120) else (q == 200522672))) else (if q < 200526322 then (q == 200523189) else (if q < 200528322 then (q == 200526322) else (q == 200528322))))) else (if q < 200542318 then (if q < 200536733 then (if q < 200536438 then (q == 200535717) else (if q < 200536529 then (q == 200536438) else (q == 200536529))) else (if q < 200541171 then (q == 200536733) else (if q < 200542176 then (q == 200541171) else (q == 200542176)))) else (if q < 200548944 then (if q < 200543728 then (q == 200542318) else (if q < 200545974 then (q == 200543728) else (q == 200545974))) else (if q < 200552594 then (q == 200548944) else (if q < 200556000 then (q == 200552594) else (q == 200556000)))))))) else (if q < 200721714 then (if q < 200665655 then (if q < 200600392 then (if q < 200577386 then (if q < 200571815 then (if q < 200570863 then (q == 200563202) else (q == 200570863)) else (if q < 200574513 then (q == 200571815) else (if q < 200574538 then (q == 200574513) else (q == 200574538)))) else (if q < 200586957 then (if q < 200580730 then (q == 200577386) else (if q < 200583307 then (q == 200580730) else (q == 200583307))) else (if q < 200592765 then (q == 200586957) else (if q < 200597596 then (q == 200592765) else (q == 200597596))))) else (if q < 200635088 then (if q < 200606001 then (if q < 200600942 then (q == 200600392) else (q == 200600942)) else (if q < 200627273 then (q == 200606001) else (if q < 200630923 then (q == 200627273) else (q == 200630923)))) else (if q < 200649018 then (if q < 200642099 then (q == 200635088) else (if q < 200642386 then (q == 200642099) else (q == 200642386))) else (if q < 200658479 then (q == 200649018) else (if q < 200662724 then (q == 200658479) else (q == 200662724)))))) else (if q < 200701032 then (if q < 200679676 then (if q < 200669060 then (if q < 200666374 then (q == 200665655) else (q == 200666374)) else (if q < 200671401 then (q == 200669060) else (if q < 200677476 then (q == 200671401) else (q == 200677476)))) else (if q < 200692162 then (if q < 200682304 then (q == 200679676) else (if q < 200691012 then (q == 200682304) else (q == 200691012))) else (if q < 200694175 then (q == 200692162) else (if q < 200695239 then (q == 200694175) else (q == 200695239))))) else (if q < 200711106 then (if q < 200710059 then (if q < 200709950 then (q == 200701032) else (if q < 200710001 then (q == 200709950) else (q == 200710001))) else (if q < 200710288 then (q == 200710059) else (if q < 200710483 then (q == 200710288) else (q == 200710483)))) else (if q < 200713788 then (if q < 200712887 then (q == 200711106) else (if q < 200713447 then (q == 200712887) else (q == 200713447))) else (if q < 200717749 then (q == 200713788) else (if q < 200719538 then (q == 200717749) else (q == 200719538))))))) else (if q < 200794696 then (if q < 200739053 then (if q < 200726559 then (if q < 200724671 then (if q < 200724185 then (q == 200721714) else (q == 200724185)) else (if q < 200726407 then (q == 200724671) else (if q < 200726420 then (q == 200726407) else (q == 200726420)))) else (if q < 200730272 then (if q < 200730057 then (q == 200726559) else (if q < 200730135 then (q == 200730057) else (q == 200730135))) else (if q < 200730746 then (q == 200730272) else (if q < 200733591 then (q == 200730746) else (q == 200733591))))) else (if q < 200761932 then (if q < 200754679 then (if q < 200742817 then (q == 200739053) else (if q < 200752821 then (q == 200742817) else (q == 200752821))) else (if q < 200759850 then (q == 200754679) else (if q < 200760429 then (q == 200759850) else (q == 200760429)))) else (if q < 200778235 then (if q < 200767631 then (q == 200761932) else (if q < 200778160 then (q == 200767631) else (q == 200778160))) else (if q < 200782217 then (q == 200778235) else (if q < 200793903 then (q == 200782217) else (q == 200793903)))))) else (if q < 200833853 then (if q < 200815822 then (if q < 200807145 then (if q < 200796673 then (q == 200794696) else (q == 200796673)) else (if q < 200810852 then (q == 200807145) else (if q < 200813537 then (q == 200810852) else (q == 200813537)))) else (if q < 200820229 then (if q < 200817742 then (q == 200815822) else (if q < 200818053 then (q == 200817742) else (q == 200818053))) else (if q < 200822751 then (q == 200820229) else (if q < 200828266 then (q == 200822751) else (q == 200828266))))) else (if q < 200873893 then (if q < 200869444 then (if q < 200837503 then (q == 200833853) else (if q < 200843066 then (q == 200837503) else (q == 200843066))) else (if q < 200872232 then (q == 200869444) else (if q < 200873282 then (q == 200872232) else (q == 200873282)))) else (if q < 200883323 then (if q < 200874057 then (q == 200873893) else (if q < 200881572 then (q == 200874057) else (q == 200881572))) else (if q < 200887878 then (q == 200883323) else (if q < 200890740 then (q == 200887878) else (q == 200890740))))))))) else (if q < 201298157 then (if q < 201117678 then (if q < 200988757 then (if q < 200933943 then (if q < 200911910 then (if q < 200907660 then (if q < 200902216 then (q == 200898566) else (q == 200902216)) else (if q < 200907683 then (q == 200907660) else (if q < 200911434 then (q == 200907683) else (q == 200911434)))) else (if q < 200924161 then (if q < 200919077 then (q == 200911910) else (if q < 200920407 then (q == 200919077) else (q == 200920407))) else (if q < 200930803 then (q == 200924161) else (if q < 200932734 then (q == 200930803) else (q == 200932734))))) else (if q < 200954256 then (if q < 200937593 then (if q < 200935716 then (q == 200933943) else (q == 200935716)) else (if q < 200941727 then (q == 200937593) else (if q < 200950915 then (q == 200941727) else (q == 200950915)))) else (if q < 200964695 then (if q < 200960889 then (q == 200954256) else (if q < 200961200 then (q == 200960889) else (q == 200961200))) else (if q < 200966565 then (q == 200964695) else (if q < 200981488 then (q == 200966565) else (q == 200981488)))))) else (if q < 201045425 then (if q < 201011146 then (if q < 200998140 then (if q < 200991681 then (q == 200988757) else (q == 200991681)) else (if q < 201002168 then (q == 200998140) else (if q < 201008014 then (q == 201002168) else (q == 201008014)))) else (if q < 201022699 then (if q < 201014796 then (q == 201011146) else (if q < 201019136 then (q == 201014796) else (q == 201019136))) else (if q < 201023844 then (q == 201022699) else (if q < 201023939 then (q == 201023844) else (q == 201023939))))) else (if q < 201103492 then (if q < 201063594 then (if q < 201053140 then (q == 201045425) else (if q < 201056790 then (q == 201053140) else (q == 201056790))) else (if q < 201077200 then (q == 201063594) else (if q < 201078812 then (q == 201077200) else (q == 201078812)))) else (if q < 201113700 then (if q < 201105380 then (q == 201103492) else (if q < 201108538 then (q == 201105380) else (q == 201108538))) else (if q < 201114624 then (q == 201113700) else (if q < 201117508 then (q == 201114624) else (q == 201117508))))))) else (if q < 201177375 then (if q < 201131458 then (if q < 201120850 then (if q < 201119745 then (if q < 201119694 then (q == 201117678) else (q == 201119694)) else (if q < 201120032 then (q == 201119745) else (if q < 201120227 then (q == 201120032) else (q == 201120227)))) else (if q < 201123839 then (if q < 201122631 then (q == 201120850) else (if q < 201123532 then (q == 201122631) else (q == 201123532))) else (if q < 201126541 then (q == 201123839) else (if q < 201127493 then (q == 201126541) else (q == 201127493))))) else (if q < 201144345 then (if q < 201138163 then (if q < 201133929 then (q == 201131458) else (if q < 201135995 then (q == 201133929) else (q == 201135995))) else (if q < 201140016 then (q == 201138163) else (if q < 201143525 then (q == 201140016) else (q == 201143525)))) else (if q < 201152561 then (if q < 201145315 then (q == 201144345) else (if q < 201147995 then (q == 201145315) else (q == 201147995))) else (if q < 201170173 then (q == 201152561) else (if q < 201172568 then (q == 201170173) else (q == 201172568)))))) else (if q < 201225566 then (if q < 201202231 then (if q < 201186789 then (if q < 201178902 then (q == 201177375) else (q == 201178902)) else (if q < 201201620 then (q == 201186789) else (if q < 201201931 then (q == 201201620) else (q == 201201931)))) else (if q < 201214368 then (if q < 201203647 then (q == 201202231) else (if q < 201207313 then (q == 201203647) else (q == 201207313))) else (if q < 201217873 then (q == 201214368) else (if q < 201220596 then (q == 201217873) else (q == 201220596))))) else (if q < 201281310 then (if q < 201253385 then (if q < 201227862 then (q == 201225566) else (if q < 201250434 then (q == 201227862) else (q == 201250434))) else (if q < 201255504 then (q == 201253385) else (if q < 201256105 then (q == 201255504) else (q == 201256105)))) else (if q < 201289538 then (if q < 201281452 then (q == 201281310) else (if q < 201281976 then (q == 201281452) else (q == 201281976))) else (if q < 201292450 then (q == 201289538) else (if q < 201298099 then (q == 201292450) else (q == 201298099)))))))) else (if q < 201486498 then (if q < 201419746 then (if q < 201379948 then (if q < 201316006 then (if q < 201302944 then (if q < 201301611 then (q == 201298157) else (q == 201301611)) else (if q < 201305409 then (q == 201302944) else (if q < 201313054 then (q == 201305409) else (q == 201313054)))) else (if q < 201342380 then (if q < 201317427 then (q == 201316006) else (if q < 201329936 then (q == 201317427) else (q == 201329936))) else (if q < 201365510 then (q == 201342380) else (if q < 201371931 then (q == 201365510) else (q == 201371931))))) else (if q < 201417914 then (if q < 201386046 then (if q < 201381110 then (q == 201379948) else (q == 201381110)) else (if q < 201389304 then (q == 201386046) else (if q < 201416595 then (q == 201389304) else (q == 201416595)))) else (if q < 201419264 then (if q < 201418248 then (q == 201417914) else (if q < 201419213 then (q == 201418248) else (q == 201419213))) else (if q < 201419322 then (q == 201419264) else (if q < 201419551 then (q == 201419322) else (q == 201419551)))))) else (if q < 201442565 then (if q < 201428511 then (if q < 201422150 then (if q < 201420369 then (q == 201419746) else (q == 201420369)) else (if q < 201423051 then (q == 201422150) else (if q < 201427012 then (q == 201423051) else (q == 201427012)))) else (if q < 201433588 then (if q < 201430977 then (q == 201428511) else (if q < 201433448 then (q == 201430977) else (q == 201433448))) else (if q < 201435597 then (q == 201433588) else (if q < 201439535 then (q == 201435597) else (q == 201439535))))) else (if q < 201470020 then (if q < 201459153 then (if q < 201452080 then (q == 201442565) else (if q < 201458680 then (q == 201452080) else (q == 201458680))) else (if q < 201466881 then (q == 201459153) else (if q < 201469692 then (q == 201466881) else (q == 201469692)))) else (if q < 201477557 then (if q < 201473653 then (q == 201470020) else (if q < 201476894 then (q == 201473653) else (q == 201476894))) else (if q < 201483134 then (q == 201477557) else (if q < 201486228 then (q == 201483134) else (q == 201486228))))))) else (if q < 201581495 then (if q < 201537529 then (if q < 201520115 then (if q < 201502330 then (if q < 201492563 then (q == 201486498) else (q == 201492563)) else (if q < 201503166 then (q == 201502330) else (if q < 201506278 then (q == 201503166) else (q == 201506278)))) else (if q < 201526824 then (if q < 201522041 then (q == 201520115) else (if q < 201525085 then (q == 201522041) else (q == 201525085))) else (if q < 201534093 then (q == 201526824) else (if q < 201535834 then (q == 201534093) else (q == 201535834))))) else (if q < 201560874 then (if q < 201549121 then (if q < 201542233 then (q == 201537529) else (if q < 201548917 then (q == 201542233) else (q == 201548917))) else (if q < 201552567 then (q == 201549121) else (if q < 201553269 then (q == 201552567) else (q == 201553269)))) else (if q < 201571658 then (if q < 201563769 then (q == 201560874) else (if q < 201570667 then (q == 201563769) else (q == 201570667))) else (if q < 201578316 then (q == 201571658) else (if q < 201578486 then (q == 201578316) else (q == 201578486)))))) else (if q < 201618783 then (if q < 201605165 then (if q < 201593118 then (if q < 201588646 then (q == 201581495) else (q == 201588646)) else (if q < 201599757 then (q == 201593118) else (if q < 201603476 then (q == 201599757) else (q == 201603476)))) else (if q < 201611885 then (if q < 201606972 then (q == 201605165) else (if q < 201609648 then (q == 201606972) else (q == 201609648))) else (if q < 201616946 then (q == 201611885) else (if q < 201616979 then (q == 201616946) else (q == 201616979))))) else (if q < 201676076 then (if q < 201658274 then (if q < 201630132 then (q == 201618783) else (if q < 201656125 then (q == 201630132) else (q == 201656125))) else (if q < 201665849 then (q == 201658274) else (if q < 201671877 then (q == 201665849) else (q == 201671877)))) else (if q < 201676328 then (if q < 201676127 then (q == 201676076) else (if q < 201676185 then (q == 201676127) else (q == 201676185))) else (if q < 201676414 then (q == 201676328) else (if q < 201676609 then (q == 201676414) else (q == 201676609)))))))))) else (if q < 202252231 then (if q < 201911004 then (if q < 201787151 then (if q < 201741887 then (if q < 201699884 then (if q < 201687840 then (if q < 201679914 then (if q < 201679013 then (q == 201677232) else (q == 201679013)) else (if q < 201680629 then (q == 201679914) else (if q < 201683875 then (q == 201680629) else (q == 201683875)))) else (if q < 201695714 then (if q < 201690311 then (q == 201687840) else (if q < 201692064 then (q == 201690311) else (q == 201692064))) else (if q < 201696398 then (q == 201695714) else (if q < 201696697 then (q == 201696398) else (q == 201696697))))) else (if q < 201708943 then (if q < 201705096 then (if q < 201700495 then (q == 201699884) else (q == 201700495)) else (if q < 201706316 then (q == 201705096) else (if q < 201707843 then (q == 201706316) else (q == 201707843)))) else (if q < 201728499 then (if q < 201721230 then (q == 201708943) else (if q < 201726555 then (q == 201721230) else (q == 201726555))) else (if q < 201733107 then (q == 201728499) else (if q < 201733757 then (q == 201733107) else (q == 201733757)))))) else (if q < 201780508 then (if q < 201763935 then (if q < 201759601 then (if q < 201752624 then (q == 201741887) else (q == 201752624)) else (if q < 201760029 then (q == 201759601) else (if q < 201763209 then (q == 201760029) else (q == 201763209)))) else (if q < 201779461 then (if q < 201779352 then (q == 201763935) else (if q < 201779403 then (q == 201779352) else (q == 201779403))) else (if q < 201779690 then (q == 201779461) else (if q < 201779885 then (q == 201779690) else (q == 201779885))))) else (if q < 201783388 then (if q < 201783190 then (if q < 201781948 then (q == 201780508) else (if q < 201782289 then (q == 201781948) else (q == 201782289))) else (if q < 201783279 then (q == 201783190) else (if q < 201783330 then (q == 201783279) else (q == 201783330)))) else (if q < 201784435 then (if q < 201783617 then (q == 201783388) else (if q < 201783812 then (q == 201783617) else (q == 201783812))) else (if q < 201786216 then (q == 201784435) else (if q < 201787117 then (q == 201786216) else (q == 201787117))))))) else (if q < 201838358 then (if q < 201798721 then (if q < 201791116 then (if q < 201787802 then (if q < 201787491 then (q == 201787151) else (q == 201787491)) else (if q < 201788075 then (q == 201787802) else (if q < 201791078 then (q == 201788075) else (q == 201791078)))) else (if q < 201794392 then (if q < 201793587 then (q == 201791116) else (if q < 201793876 then (q == 201793587) else (q == 201793876))) else (if q < 201795043 then (q == 201794392) else (if q < 201797514 then (q == 201795043) else (q == 201797514))))) else (if q < 201812389 then (if q < 201799674 then (if q < 201799048 then (q == 201798721) else (q == 201799048)) else (if q < 201803601 then (q == 201799674) else (if q < 201812219 then (q == 201803601) else (q == 201812219)))) else (if q < 201829831 then (if q < 201813000 then (q == 201812389) else (if q < 201816146 then (q == 201813000) else (q == 201816146))) else (if q < 201833758 then (q == 201829831) else (if q < 201837033 then (q == 201833758) else (q == 201837033)))))) else (if q < 201873809 then (if q < 201858510 then (if q < 201852309 then (if q < 201840960 then (q == 201838358) else (q == 201840960)) else (if q < 201852788 then (q == 201852309) else (if q < 201852915 then (q == 201852788) else (q == 201852915)))) else (if q < 201866308 then (if q < 201863305 then (q == 201858510) else (if q < 201866283 then (q == 201863305) else (q == 201866283))) else (if q < 201867232 then (q == 201866308) else (if q < 201870638 then (q == 201867232) else (q == 201870638))))) else (if q < 201900307 then (if q < 201889151 then (if q < 201885224 then (q == 201873809) else (if q < 201888165 then (q == 201885224) else (q == 201888165))) else (if q < 201897668 then (q == 201889151) else (if q < 201899996 then (q == 201897668) else (q == 201899996)))) else (if q < 201910717 then (if q < 201901595 then (q == 201900307) else (if q < 201910666 then (q == 201901595) else (q == 201910666))) else (if q < 201910775 then (q == 201910717) else (if q < 201910846 then (q == 201910775) else (q == 201910846)))))))) else (if q < 202053674 then (if q < 201971917 then (if q < 201937023 then (if q < 201918465 then (if q < 201911822 then (if q < 201911199 then (q == 201911004) else (q == 201911199)) else (if q < 201913603 then (q == 201911822) else (if q < 201914504 then (q == 201913603) else (q == 201914504)))) else (if q < 201930988 then (if q < 201922430 then (q == 201918465) else (if q < 201924901 then (q == 201922430) else (q == 201924901))) else (if q < 201932795 then (q == 201930988) else (if q < 201936445 then (q == 201932795) else (q == 201936445))))) else (if q < 201948104 then (if q < 201941634 then (if q < 201937492 then (q == 201937023) else (q == 201937492)) else (if q < 201943533 then (q == 201941634) else (if q < 201945561 then (q == 201943533) else (q == 201945561)))) else (if q < 201965368 then (if q < 201957615 then (q == 201948104) else (if q < 201961145 then (q == 201957615) else (q == 201961145))) else (if q < 201965910 then (q == 201965368) else (if q < 201968347 then (q == 201965910) else (q == 201968347)))))) else (if q < 202007362 then (if q < 201986039 then (if q < 201981012 then (if q < 201977085 then (q == 201971917) else (q == 201977085)) else (if q < 201984148 then (q == 201981012) else (if q < 201984181 then (q == 201984148) else (q == 201984181)))) else (if q < 201993565 then (if q < 201992328 then (q == 201986039) else (if q < 201993127 then (q == 201992328) else (q == 201993127))) else (if q < 201994619 then (q == 201993565) else (if q < 202002338 then (q == 201994619) else (q == 202002338))))) else (if q < 202028470 then (if q < 202020402 then (if q < 202011568 then (q == 202007362) else (if q < 202016538 then (q == 202011568) else (q == 202016538))) else (if q < 202024052 then (q == 202020402) else (if q < 202027507 then (q == 202024052) else (q == 202027507)))) else (if q < 202040768 then (if q < 202028982 then (q == 202028470) else (if q < 202040682 then (q == 202028982) else (q == 202040682))) else (if q < 202044695 then (q == 202040768) else (if q < 202044938 then (q == 202044695) else (q == 202044938))))))) else (if q < 202178365 then (if q < 202109651 then (if q < 202098567 then (if q < 202072693 then (if q < 202071799 then (q == 202053674) else (q == 202071799)) else (if q < 202072948 then (q == 202072693) else (if q < 202084422 then (q == 202072948) else (q == 202084422)))) else (if q < 202105252 then (if q < 202099723 then (q == 202098567) else (if q < 202100057 then (q == 202099723) else (q == 202100057))) else (if q < 202107912 then (q == 202105252) else (if q < 202108399 then (q == 202107912) else (q == 202108399))))) else (if q < 202148214 then (if q < 202135094 then (if q < 202122990 then (q == 202109651) else (if q < 202125061 then (q == 202122990) else (q == 202125061))) else (if q < 202137389 then (q == 202135094) else (if q < 202145028 then (q == 202137389) else (q == 202145028)))) else (if q < 202156538 then (if q < 202151828 then (q == 202148214) else (if q < 202152141 then (q == 202151828) else (q == 202152141))) else (if q < 202172082 then (q == 202156538) else (if q < 202177754 then (q == 202172082) else (q == 202177754)))))) else (if q < 202228264 then (if q < 202220417 then (if q < 202193023 then (if q < 202181198 then (q == 202178365) else (q == 202181198)) else (if q < 202212927 then (q == 202193023) else (if q < 202216854 then (q == 202212927) else (q == 202216854)))) else (if q < 202224560 then (if q < 202222231 then (q == 202220417) else (if q < 202222876 then (q == 202222231) else (q == 202222876))) else (if q < 202225564 then (q == 202224560) else (if q < 202226316 then (q == 202225564) else (q == 202226316))))) else (if q < 202245243 then (if q < 202244196 then (if q < 202244087 then (q == 202228264) else (if q < 202244138 then (q == 202244087) else (q == 202244138))) else (if q < 202244425 then (q == 202244196) else (if q < 202244620 then (q == 202244425) else (q == 202244620)))) else (if q < 202247925 then (if q < 202245663 then (q == 202245243) else (if q < 202247024 then (q == 202245663) else (q == 202247024))) else (if q < 202248304 then (q == 202247925) else (if q < 202251886 then (q == 202248304) else (q == 202251886))))))))) else (if q < 202552638 then (if q < 202456002 then (if q < 202333110 then (if q < 202276954 then (if q < 202263443 then (if q < 202256933 then (if q < 202255851 then (q == 202252231) else (q == 202255851)) else (if q < 202258322 then (q == 202256933) else (if q < 202262199 then (q == 202258322) else (q == 202262199)))) else (if q < 202265361 then (if q < 202264225 then (q == 202263443) else (if q < 202264409 then (q == 202264225) else (q == 202264409))) else (if q < 202265672 then (q == 202265361) else (if q < 202269043 then (q == 202265672) else (q == 202269043))))) else (if q < 202301768 then (if q < 202280501 then (if q < 202279528 then (q == 202276954) else (q == 202279528)) else (if q < 202287223 then (q == 202280501) else (if q < 202294566 then (q == 202287223) else (q == 202294566)))) else (if q < 202328979 then (if q < 202325507 then (q == 202301768) else (if q < 202328040 then (q == 202325507) else (q == 202328040))) else (if q < 202329434 then (q == 202328979) else (if q < 202331446 then (q == 202329434) else (q == 202331446)))))) else (if q < 202371428 then (if q < 202349959 then (if q < 202344241 then (if q < 202343215 then (q == 202333110) else (q == 202343215)) else (if q < 202346767 then (q == 202344241) else (if q < 202347292 then (q == 202346767) else (q == 202347292)))) else (if q < 202362403 then (if q < 202352700 then (q == 202349959) else (if q < 202355430 then (q == 202352700) else (q == 202355430))) else (if q < 202366407 then (q == 202362403) else (if q < 202367501 then (q == 202366407) else (q == 202367501))))) else (if q < 202398260 then (if q < 202379618 then (if q < 202374704 then (q == 202371428) else (if q < 202376195 then (q == 202374704) else (q == 202376195))) else (if q < 202392978 then (q == 202379618) else (if q < 202393892 then (q == 202392978) else (q == 202393892)))) else (if q < 202441820 then (if q < 202406369 then (q == 202398260) else (if q < 202428338 then (q == 202406369) else (q == 202428338))) else (if q < 202446847 then (q == 202441820) else (if q < 202449787 then (q == 202446847) else (q == 202449787))))))) else (if q < 202513683 then (if q < 202463801 then (if q < 202456821 then (if q < 202456111 then (if q < 202456053 then (q == 202456002) else (q == 202456053)) else (if q < 202456340 then (q == 202456111) else (if q < 202456535 then (q == 202456340) else (q == 202456535)))) else (if q < 202458939 then (if q < 202457158 then (q == 202456821) else (if q < 202458706 then (q == 202457158) else (q == 202458706))) else (if q < 202459840 then (q == 202458939) else (if q < 202462633 then (q == 202459840) else (q == 202462633))))) else (if q < 202488869 then (if q < 202476324 then (if q < 202467766 then (q == 202463801) else (if q < 202470237 then (q == 202467766) else (q == 202470237))) else (if q < 202481629 then (q == 202476324) else (if q < 202487640 then (q == 202481629) else (q == 202487640)))) else (if q < 202503139 then (if q < 202492542 then (q == 202488869) else (if q < 202498815 then (q == 202492542) else (q == 202498815))) else (if q < 202505503 then (q == 202503139) else (if q < 202506481 then (q == 202505503) else (q == 202506481)))))) else (if q < 202541724 then (if q < 202538838 then (if q < 202518666 then (if q < 202518518 then (q == 202513683) else (q == 202518518)) else (if q < 202522316 then (q == 202518666) else (if q < 202538787 then (q == 202522316) else (q == 202538787)))) else (if q < 202539320 then (if q < 202538896 then (q == 202538838) else (if q < 202539125 then (q == 202538896) else (q == 202539125))) else (if q < 202539943 then (q == 202539320) else (if q < 202539955 then (q == 202539943) else (q == 202539955))))) else (if q < 202549138 then (if q < 202548800 then (if q < 202542625 then (q == 202541724) else (if q < 202546586 then (q == 202542625) else (q == 202546586))) else (if q < 202548851 then (q == 202548800) else (if q < 202548909 then (q == 202548851) else (q == 202548909)))) else (if q < 202550551 then (if q < 202549333 then (q == 202549138) else (if q < 202549956 then (q == 202549333) else (q == 202549956))) else (if q < 202551409 then (q == 202550551) else (if q < 202551737 then (q == 202551409) else (q == 202551737)))))))) else (if q < 202634821 then (if q < 202581667 then (if q < 202565641 then (if q < 202560564 then (if q < 202556599 then (if q < 202553022 then (q == 202552638) else (q == 202553022)) else (if q < 202556904 then (q == 202556599) else (if q < 202559109 then (q == 202556904) else (q == 202559109)))) else (if q < 202565303 then (if q < 202561874 then (q == 202560564) else (if q < 202563035 then (q == 202561874) else (q == 202563035))) else (if q < 202565354 then (q == 202565303) else (if q < 202565412 then (q == 202565354) else (q == 202565412))))) else (if q < 202569141 then (if q < 202566459 then (if q < 202565836 then (q == 202565641) else (q == 202565836)) else (if q < 202568240 then (q == 202566459) else (if q < 202569122 then (q == 202568240) else (q == 202569122)))) else (if q < 202574318 then (if q < 202571654 then (q == 202569141) else (if q < 202573102 then (q == 202571654) else (q == 202573102))) else (if q < 202577067 then (q == 202574318) else (if q < 202579538 then (q == 202577067) else (q == 202579538)))))) else (if q < 202606045 then (if q < 202589266 then (if q < 202585782 then (if q < 202585625 then (q == 202581667) else (q == 202585625)) else (if q < 202587498 then (q == 202585782) else (if q < 202588109 then (q == 202587498) else (q == 202588109)))) else (if q < 202598170 then (if q < 202590020 then (q == 202589266) else (if q < 202596468 then (q == 202590020) else (q == 202596468))) else (if q < 202598197 then (q == 202598170) else (if q < 202599279 then (q == 202598197) else (q == 202599279))))) else (if q < 202618284 then (if q < 202612131 then (if q < 202606481 then (q == 202606045) else (if q < 202608908 then (q == 202606481) else (q == 202608908))) else (if q < 202612949 then (q == 202612131) else (if q < 202615782 then (q == 202612949) else (q == 202615782)))) else (if q < 202622984 then (if q < 202621402 then (q == 202618284) else (if q < 202622740 then (q == 202621402) else (q == 202622740))) else (if q < 202631171 then (q == 202622984) else (if q < 202632753 then (q == 202631171) else (q == 202632753))))))) else (if q < 202675416 then (if q < 202651564 then (if q < 202649256 then (if q < 202643281 then (if q < 202640749 then (q == 202634821) else (q == 202640749)) else (if q < 202644659 then (q == 202643281) else (if q < 202646286 then (q == 202644659) else (q == 202646286)))) else (if q < 202650517 then (if q < 202650408 then (q == 202649256) else (if q < 202650459 then (q == 202650408) else (q == 202650459))) else (if q < 202650746 then (q == 202650517) else (if q < 202650941 then (q == 202650746) else (q == 202650941))))) else (if q < 202662172 then (if q < 202654246 then (if q < 202653345 then (q == 202651564) else (if q < 202653735 then (q == 202653345) else (q == 202653735))) else (if q < 202654672 then (q == 202654246) else (if q < 202657103 then (q == 202654672) else (q == 202657103)))) else (if q < 202670730 then (if q < 202664643 then (q == 202662172) else (if q < 202667116 then (q == 202664643) else (q == 202667116))) else (if q < 202671175 then (q == 202670730) else (if q < 202675105 then (q == 202671175) else (q == 202675105)))))) else (if q < 202722641 then (if q < 202693550 then (if q < 202683275 then (if q < 202677662 then (q == 202675416) else (q == 202677662)) else (if q < 202683619 then (q == 202683275) else (if q < 202693411 then (q == 202683619) else (q == 202693411)))) else (if q < 202708089 then (if q < 202700887 then (q == 202693550) else (if q < 202701069 then (q == 202700887) else (q == 202701069))) else (if q < 202711082 then (q == 202708089) else (if q < 202713039 then (q == 202711082) else (q == 202713039))))) else (if q < 202746533 then (if q < 202734361 then (if q < 202725415 then (q == 202722641) else (if q < 202727585 then (q == 202725415) else (q == 202727585))) else (if q < 202736520 then (q == 202734361) else (if q < 202740069 then (q == 202736520) else (q == 202740069)))) else (if q < 202757820 then (if q < 202751310 then (q == 202746533) else (if q < 202756280 then (q == 202751310) else (q == 202756280))) else (if q < 202760002 then (q == 202757820) else (if q < 202761493 then (q == 202760002) else (q == 202761493))))))))))))
private def positives : List ℕ := [198736324,199013014,199262440,199346284,199380647,199445908,199529387,199631193,199745580,200279971,200467730,200493496,200971366,201119803,201238010,201488556,201525578,202203620,202634408,202658207,202717418]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def lowFrozen : List ℕ := eval% lowValues 198602359 202762739
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def lowEq : lowValues 198602359 202762739=lowFrozen := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def classifiesLow : lowFrozen.all (fun q => positives.contains q || lowHit q)=true := by
  decide +kernel

private theorem no_extra (k q : ℕ) (lo : 198602359≤q) (hi : q<202762739) (hL : low q)
    (hH : ∃ a ∈ (List.range 51).sublistsLen k, ∃ b ∈ (List.range' 51 17).sublistsLen k,
      q = 156659319 + (a.map (fun i => v 50-v i)).sum + (b.map (fun i => v i-v 50)).sum)
    (safe : (outputs k (clipped ups k 0 46103420)).all (fun q => !lowHit q)=true) :
    q∈positives := by
  have point := (low_mem 198602359 202762739 q (by decide)).mpr ⟨⟨lo,hi⟩,hL⟩
  rw [lowEq] at point
  have recorded := List.all_eq_true.mp classifiesLow q point
  have seen := in_outputs k q lo hi hH
  have misses := List.all_eq_true.mp safe q seen
  cases bit : lowHit q with
  | false =>
    apply List.contains_iff_mem.mp
    simpa only [bit,Bool.or_false] using recorded
  | true => simp [bit] at misses


private def u3part0 : List ℕ := [44832478,46051934,44084943,45165619,43081810,42069422,40102431,33799001,45616405,44604017,42637026,43717702,41633893,40621505,38654514,32351084,42970167,40886358,39873970,37906979,31603549,27621037,45642885,43559076,42546688,40579697,41660373,39576564,38564176,36597185,30293755,40912838,38829029,37816641,35849650]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part0 : (outputs 3 u3part0).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part1 : List ℕ := [29546220,25563708,39464921,37381112,36368724,34401733,28098303]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part1 : (outputs 3 u3part1).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part2 : List ℕ := [24115791,23368256,44986776,42902967,41890579,39923588,41004264,38920455]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part2 : (outputs 3 u3part2).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part3 : List ℕ := [37908067,35941076,29637646,40256729,38172920,37160532,35193541,28890111,24907599,38808812,36725003,35712615]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part3 : (outputs 3 u3part3).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part4 : List ℕ := [33745624,27442194,23459682]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part4 : (outputs 3 u3part4).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part5 : List ℕ := [22712147,44691373,36751483,34667674,33655286,31688295]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part5 : (outputs 3 u3part5).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part6 : List ℕ := [25384865,21402353]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part6 : (outputs 3 u3part6).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part7 : List ℕ := [20654818]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part7 : (outputs 3 u3part7).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part8 : List ℕ := [19206901,43104427,41020618,40008230,38041239,39121915,37038106,36025718,34058727]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part8 : (outputs 3 u3part8).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part9 : List ℕ := [27755297,38374380,36290571,35278183,33311192,27007762]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part9 : (outputs 3 u3part9).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part10 : List ℕ := [23025250,44866353,36926463,34842654,33830266,31863275]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part10 : (outputs 3 u3part10).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part11 : List ℕ := [25559845,21577333]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part11 : (outputs 3 u3part11).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part12 : List ℕ := [20829798,42809024,34869134,32785325,31772937,29805946]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part12 : (outputs 3 u3part12).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part13 : List ℕ := [23502516]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part13 : (outputs 3 u3part13).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part14 : List ℕ := [19520004]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part14 : (outputs 3 u3part14).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part15 : List ℕ := [18772469]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part15 : (outputs 3 u3part15).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part16 : List ℕ := [17324552]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part16 : (outputs 3 u3part16).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part17 : List ℕ := [45879186,42152915,34213025,32129216,31116828,29149837,22846407]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part17 : (outputs 3 u3part17).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part18 : List ℕ := [18863895]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part18 : (outputs 3 u3part18).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part19 : List ℕ := [18116360]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part19 : (outputs 3 u3part19).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part20 : List ℕ := [16668443]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part20 : (outputs 3 u3part20).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part21 : List ℕ := [14611114]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part21 : (outputs 3 u3part21).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part22 : List ℕ := [45566214,44553826,41346593,39262784,38250396,36283405,45303971,37364081,35280272,34267884,32300893,25997463,44556436,36616546,34532737,33520349,31553358]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part22 : (outputs 3 u3part22).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part23 : List ℕ := [25249928]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part23 : (outputs 3 u3part23).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part24 : List ℕ := [21267416,43108519,35168629,33084820,32072432,30105441]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part24 : (outputs 3 u3part24).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part25 : List ℕ := [23802011]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part25 : (outputs 3 u3part25).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part26 : List ℕ := [19819499]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part26 : (outputs 3 u3part26).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part27 : List ℕ := [19071964,44777461,41051190,33111300,31027491]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part27 : (outputs 3 u3part27).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part28 : List ℕ := [30015103,28048112,21744682]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part28 : (outputs 3 u3part28).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part29 : List ℕ := [17762170]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part29 : (outputs 3 u3part29).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part30 : List ℕ := [17014635]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part30 : (outputs 3 u3part30).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part31 : List ℕ := [15566718]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part31 : (outputs 3 u3part31).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part32 : List ℕ := [44121352,40395081,32455191,30371382,29358994,27392003]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part32 : (outputs 3 u3part32).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part33 : List ℕ := [21088573]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part33 : (outputs 3 u3part33).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part34 : List ℕ := [17106061]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part34 : (outputs 3 u3part34).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part35 : List ℕ := [16358526]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part35 : (outputs 3 u3part35).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part36 : List ℕ := [14910609]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part36 : (outputs 3 u3part36).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part37 : List ℕ := [12853280]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part37 : (outputs 3 u3part37).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part38 : List ℕ := [42239003,38512732,30572842,28489033,27476645]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part38 : (outputs 3 u3part38).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part39 : List ℕ := [25509654]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part39 : (outputs 3 u3part39).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part40 : List ℕ := [19206224]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part40 : (outputs 3 u3part40).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part41 : List ℕ := [15223712]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part41 : (outputs 3 u3part41).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part42 : List ℕ := [14476177]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part42 : (outputs 3 u3part42).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part43 : List ℕ := [13028260]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part43 : (outputs 3 u3part43).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part44 : List ℕ := [10970931]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part44 : (outputs 3 u3part44).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part45 : List ℕ := [10314822]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part45 : (outputs 3 u3part45).all (fun q => !lowHit q)=true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def upperEq3 : clipped ups 3 0 46103420 = u3part0 ++ (u3part1 ++ (u3part2 ++ (u3part3 ++ (u3part4 ++ (u3part5 ++ (u3part6 ++ (u3part7 ++ (u3part8 ++ (u3part9 ++ (u3part10 ++ (u3part11 ++ (u3part12 ++ (u3part13 ++ (u3part14 ++ (u3part15 ++ (u3part16 ++ (u3part17 ++ (u3part18 ++ (u3part19 ++ (u3part20 ++ (u3part21 ++ (u3part22 ++ (u3part23 ++ (u3part24 ++ (u3part25 ++ (u3part26 ++ (u3part27 ++ (u3part28 ++ (u3part29 ++ (u3part30 ++ (u3part31 ++ (u3part32 ++ (u3part33 ++ (u3part34 ++ (u3part35 ++ (u3part36 ++ (u3part37 ++ (u3part38 ++ (u3part39 ++ (u3part40 ++ (u3part41 ++ (u3part42 ++ (u3part43 ++ (u3part44 ++ (u3part45))))))))))))))))))))))))))))))))))))))))))))) := by
  decide +kernel

private theorem finalSafe3 : (outputs 3 (clipped ups 3 0 46103420)).all
    (fun q => !lowHit q)=true := by
  rw [upperEq3]
  simp only [outputs_append,List.all_append,clean3part0, clean3part1, clean3part2, clean3part3, clean3part4, clean3part5, clean3part6, clean3part7, clean3part8, clean3part9, clean3part10, clean3part11, clean3part12, clean3part13, clean3part14, clean3part15, clean3part16, clean3part17, clean3part18, clean3part19, clean3part20, clean3part21, clean3part22, clean3part23, clean3part24, clean3part25, clean3part26, clean3part27, clean3part28, clean3part29, clean3part30, clean3part31, clean3part32, clean3part33, clean3part34, clean3part35, clean3part36, clean3part37, clean3part38, clean3part39, clean3part40, clean3part41, clean3part42, clean3part43, clean3part44, clean3part45,Bool.and_self]

set_option maxRecDepth 10000 in
private theorem result : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1.H3 := by
  intro q lo hi low k lower upper high
  have rank : k=3 := by omega
  subst k
  exact no_extra 3 q lo hi low high finalSafe3

end Sparse148Arithmetic

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1.H3 := Sparse148Arithmetic.result
