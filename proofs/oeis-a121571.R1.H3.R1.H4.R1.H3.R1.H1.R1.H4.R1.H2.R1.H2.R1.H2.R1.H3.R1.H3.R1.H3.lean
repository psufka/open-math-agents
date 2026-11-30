import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
    (clipped downs k (196898389-(156659319+u)) (198602359-(156659319+u))).map (fun d => 156659319+d+u))

private theorem in_outputs (k q : ℕ) (lo : 196898389≤q) (hi : q<198602359)
    (h : ∃ a ∈ (List.range 51).sublistsLen k, ∃ b ∈ (List.range' 51 17).sublistsLen k,
      q = 156659319 + (a.map (fun i => v 50-v i)).sum + (b.map (fun i => v i-v 50)).sum) :
    q∈outputs k (clipped ups k 0 41943040) := by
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

private def lowHit (q : ℕ) : Bool := (if q < 198002485 then (if q < 197478233 then (if q < 197250383 then (if q < 197028674 then (if q < 196963372 then (if q < 196936813 then (if q < 196915828 then (if q < 196913312 then (if q < 196910732 then (q == 196904733) else (q == 196910732)) else (if q < 196914894 then (q == 196913312) else (if q < 196914941 then (q == 196914894) else (q == 196914941)))) else (if q < 196920406 then (if q < 196916026 then (q == 196915828) else (if q < 196918444 then (q == 196916026) else (q == 196918444))) else (if q < 196922890 then (q == 196920406) else (if q < 196932120 then (q == 196922890) else (q == 196932120))))) else (if q < 196947897 then (if q < 196944025 then (if q < 196937853 then (q == 196936813) else (if q < 196940047 then (q == 196937853) else (q == 196940047))) else (if q < 196946446 then (q == 196944025) else (if q < 196947198 then (q == 196946446) else (q == 196947198)))) else (if q < 196951205 then (if q < 196948140 then (q == 196947897) else (if q < 196949257 then (q == 196948140) else (q == 196949257))) else (if q < 196961587 then (q == 196951205) else (if q < 196962969 then (q == 196961587) else (q == 196962969)))))) else (if q < 197002723 then (if q < 196979976 then (if q < 196975049 then (if q < 196965435 then (q == 196963372) else (if q < 196974315 then (q == 196965435) else (q == 196974315))) else (if q < 196975552 then (q == 196975049) else (if q < 196976269 then (q == 196975552) else (q == 196976269)))) else (if q < 196993229 then (if q < 196985341 then (q == 196979976) else (if q < 196993223 then (q == 196985341) else (q == 196993223))) else (if q < 196995365 then (q == 196993229) else (if q < 196996562 then (q == 196995365) else (q == 196996562))))) else (if q < 197021716 then (if q < 197020669 then (if q < 197020560 then (q == 197002723) else (if q < 197020611 then (q == 197020560) else (q == 197020611))) else (if q < 197020898 then (q == 197020669) else (if q < 197021093 then (q == 197020898) else (q == 197021093)))) else (if q < 197024398 then (if q < 197023497 then (q == 197021716) else (if q < 197024199 then (q == 197023497) else (q == 197024199))) else (if q < 197028359 then (q == 197024398) else (if q < 197028408 then (q == 197028359) else (q == 197028408))))))) else (if q < 197126428 then (if q < 197070402 then (if q < 197035661 then (if q < 197032324 then (if q < 197031235 then (q == 197028674) else (q == 197031235)) else (if q < 197034795 then (q == 197032324) else (if q < 197035223 then (q == 197034795) else (q == 197035223)))) else (if q < 197053427 then (if q < 197036624 then (q == 197035661) else (if q < 197040882 then (q == 197036624) else (q == 197040882))) else (if q < 197058545 then (q == 197053427) else (if q < 197062913 then (q == 197058545) else (q == 197062913))))) else (if q < 197092133 then (if q < 197078241 then (if q < 197071039 then (q == 197070402) else (if q < 197074201 then (q == 197071039) else (q == 197074201))) else (if q < 197082370 then (q == 197078241) else (if q < 197084116 then (q == 197082370) else (q == 197084116)))) else (if q < 197110529 then (if q < 197092357 then (q == 197092133) else (if q < 197104513 then (q == 197092357) else (q == 197104513))) else (if q < 197117081 then (q == 197110529) else (if q < 197118010 then (q == 197117081) else (q == 197118010)))))) else (if q < 197214392 then (if q < 197163814 then (if q < 197146152 then (if q < 197126432 then (q == 197126428) else (if q < 197138876 then (q == 197126432) else (q == 197138876))) else (if q < 197155651 then (q == 197146152) else (if q < 197161607 then (q == 197155651) else (q == 197161607)))) else (if q < 197182842 then (if q < 197174382 then (q == 197163814) else (if q < 197179747 then (q == 197174382) else (q == 197179747))) else (if q < 197199803 then (q == 197182842) else (if q < 197210251 then (q == 197199803) else (q == 197210251))))) else (if q < 197247659 then (if q < 197224801 then (if q < 197218293 then (q == 197214392) else (if q < 197220707 then (q == 197218293) else (q == 197220707))) else (if q < 197235167 then (q == 197224801) else (if q < 197242704 then (q == 197235167) else (q == 197242704)))) else (if q < 197249336 then (if q < 197249227 then (q == 197247659) else (if q < 197249278 then (q == 197249227) else (q == 197249278))) else (if q < 197249565 then (q == 197249336) else (if q < 197249760 then (q == 197249565) else (q == 197249760)))))))) else (if q < 197345849 then (if q < 197270731 then (if q < 197260334 then (if q < 197256547 then (if q < 197253065 then (if q < 197252164 then (q == 197250383) else (q == 197252164)) else (if q < 197254118 then (q == 197253065) else (if q < 197256496 then (q == 197254118) else (q == 197256496)))) else (if q < 197257029 then (if q < 197256834 then (q == 197256547) else (if q < 197257026 then (q == 197256834) else (q == 197257026))) else (if q < 197257652 then (q == 197257029) else (if q < 197259433 then (q == 197257652) else (q == 197259433))))) else (if q < 197264295 then (if q < 197262488 then (if q < 197260991 then (q == 197260334) else (if q < 197261242 then (q == 197260991) else (q == 197261242))) else (if q < 197263462 then (q == 197262488) else (if q < 197263767 then (q == 197263462) else (q == 197263767)))) else (if q < 197267477 then (if q < 197264516 then (q == 197264295) else (if q < 197264930 then (q == 197264516) else (q == 197264930))) else (if q < 197268260 then (q == 197267477) else (if q < 197269549 then (q == 197268260) else (q == 197269549)))))) else (if q < 197306908 then (if q < 197282094 then (if q < 197276818 then (if q < 197272291 then (q == 197270731) else (if q < 197276776 then (q == 197272291) else (q == 197276776))) else (if q < 197278677 then (q == 197276818) else (if q < 197281976 then (q == 197278677) else (q == 197281976)))) else (if q < 197298798 then (if q < 197284606 then (q == 197282094) else (if q < 197289363 then (q == 197284606) else (q == 197289363))) else (if q < 197299706 then (q == 197298798) else (if q < 197299893 then (q == 197299706) else (q == 197299893))))) else (if q < 197319154 then (if q < 197313007 then (if q < 197306975 then (q == 197306908) else (if q < 197308314 then (q == 197306975) else (q == 197308314))) else (if q < 197313530 then (q == 197313007) else (if q < 197314177 then (q == 197313530) else (q == 197314177)))) else (if q < 197333180 then (if q < 197329790 then (q == 197319154) else (if q < 197331945 then (q == 197329790) else (q == 197331945))) else (if q < 197340449 then (q == 197333180) else (if q < 197342284 then (q == 197340449) else (q == 197342284))))))) else (if q < 197405109 then (if q < 197389422 then (if q < 197367543 then (if q < 197362368 then (if q < 197352537 then (q == 197345849) else (if q < 197355099 then (q == 197352537) else (q == 197355099))) else (if q < 197364198 then (q == 197362368) else (if q < 197366180 then (q == 197364198) else (q == 197366180)))) else (if q < 197377096 then (if q < 197373747 then (q == 197367543) else (if q < 197374812 then (q == 197373747) else (q == 197374812))) else (if q < 197377865 then (q == 197377096) else (if q < 197381214 then (q == 197377865) else (q == 197381214))))) else (if q < 197394813 then (if q < 197394331 then (if q < 197389993 then (q == 197389422) else (if q < 197394280 then (q == 197389993) else (q == 197394280))) else (if q < 197394389 then (q == 197394331) else (if q < 197394618 then (q == 197394389) else (q == 197394618)))) else (if q < 197398118 then (if q < 197395436 then (q == 197394813) else (if q < 197397217 then (q == 197395436) else (q == 197397217))) else (if q < 197398724 then (q == 197398118) else (if q < 197402079 then (q == 197398724) else (q == 197402079)))))) else (if q < 197443810 then (if q < 197418778 then (if q < 197411509 then (if q < 197406044 then (q == 197405109) else (if q < 197408515 then (q == 197406044) else (q == 197408515))) else (if q < 197414602 then (q == 197411509) else (if q < 197415113 then (q == 197414602) else (q == 197415113)))) else (if q < 197437024 then (if q < 197419090 then (q == 197418778) else (if q < 197427147 then (q == 197419090) else (q == 197427147))) else (if q < 197438402 then (q == 197437024) else (if q < 197439350 then (q == 197438402) else (q == 197439350))))) else (if q < 197454229 then (if q < 197446960 then (if q < 197444759 then (q == 197443810) else (if q < 197446297 then (q == 197444759) else (q == 197446297))) else (if q < 197451961 then (q == 197446960) else (if q < 197454135 then (q == 197451961) else (q == 197454135)))) else (if q < 197465768 then (if q < 197457749 then (q == 197454229) else (if q < 197463309 then (q == 197457749) else (q == 197463309))) else (if q < 197467005 then (q == 197465768) else (if q < 197477456 then (q == 197467005) else (q == 197477456))))))))) else (if q < 197683728 then (if q < 197553991 then (if q < 197515616 then (if q < 197493411 then (if q < 197486145 then (if q < 197485663 then (if q < 197485612 then (q == 197478233) else (q == 197485612)) else (if q < 197485721 then (q == 197485663) else (if q < 197485950 then (q == 197485721) else (q == 197485950)))) else (if q < 197489450 then (if q < 197486768 then (q == 197486145) else (if q < 197488549 then (q == 197486768) else (q == 197488549))) else (if q < 197489512 then (q == 197489450) else (if q < 197490370 then (q == 197489512) else (q == 197490370))))) else (if q < 197502720 then (if q < 197499847 then (if q < 197497376 then (q == 197493411) else (if q < 197498963 then (q == 197497376) else (q == 197498963))) else (if q < 197500152 then (q == 197499847) else (if q < 197502498 then (q == 197500152) else (q == 197502498)))) else (if q < 197510295 then (if q < 197503716 then (q == 197502720) else (if q < 197505934 then (q == 197503716) else (q == 197505934))) else (if q < 197510643 then (q == 197510295) else (if q < 197512596 then (q == 197510643) else (q == 197512596)))))) else (if q < 197527114 then (if q < 197521462 then (if q < 197521124 then (if q < 197517912 then (q == 197515616) else (if q < 197518479 then (q == 197517912) else (q == 197518479))) else (if q < 197521175 then (q == 197521124) else (if q < 197521233 then (q == 197521175) else (q == 197521233)))) else (if q < 197522280 then (if q < 197521657 then (q == 197521462) else (if q < 197522035 then (q == 197521657) else (q == 197522035))) else (if q < 197524061 then (q == 197522280) else (if q < 197524962 then (q == 197524061) else (q == 197524962))))) else (if q < 197536091 then (if q < 197532888 then (if q < 197528923 then (q == 197527114) else (if q < 197531000 then (q == 197528923) else (q == 197531000))) else (if q < 197535009 then (q == 197532888) else (if q < 197535359 then (q == 197535009) else (q == 197535359)))) else (if q < 197541446 then (if q < 197539307 then (q == 197536091) else (if q < 197539529 then (q == 197539307) else (q == 197539529))) else (if q < 197543293 then (q == 197541446) else (if q < 197548943 then (q == 197543293) else (q == 197548943))))))) else (if q < 197633300 then (if q < 197600134 then (if q < 197578493 then (if q < 197566715 then (if q < 197556562 then (q == 197553991) else (if q < 197566179 then (q == 197556562) else (q == 197566179))) else (if q < 197569565 then (q == 197566715) else (if q < 197571603 then (q == 197569565) else (q == 197571603)))) else (if q < 197591484 then (if q < 197578805 then (q == 197578493) else (if q < 197590592 then (q == 197578805) else (q == 197590592))) else (if q < 197592013 then (q == 197591484) else (if q < 197593130 then (q == 197592013) else (q == 197593130))))) else (if q < 197618089 then (if q < 197608534 then (if q < 197603928 then (q == 197600134) else (if q < 197605077 then (q == 197603928) else (q == 197605077))) else (if q < 197608709 then (q == 197608534) else (if q < 197610606 then (q == 197608709) else (q == 197610606)))) else (if q < 197627136 then (if q < 197625358 then (q == 197618089) else (if q < 197626996 then (q == 197625358) else (q == 197626996))) else (if q < 197631430 then (q == 197627136) else (if q < 197633249 then (q == 197631430) else (q == 197633249)))))) else (if q < 197647894 then (if q < 197637087 then (if q < 197633782 then (if q < 197633358 then (q == 197633300) else (if q < 197633587 then (q == 197633358) else (q == 197633587))) else (if q < 197634405 then (q == 197633782) else (if q < 197636186 then (q == 197634405) else (q == 197636186)))) else (if q < 197644416 then (if q < 197639440 then (q == 197637087) else (if q < 197641048 then (q == 197639440) else (q == 197641048))) else (if q < 197645013 then (q == 197644416) else (if q < 197647484 then (q == 197645013) else (q == 197647484))))) else (if q < 197666116 then (if q < 197655696 then (if q < 197649685 then (q == 197647894) else (if q < 197653571 then (q == 197649685) else (q == 197653571))) else (if q < 197657403 then (q == 197655696) else (if q < 197663862 then (q == 197657403) else (q == 197663862)))) else (if q < 197682802 then (if q < 197671862 then (q == 197666116) else (if q < 197674147 then (q == 197671862) else (q == 197674147))) else (if q < 197683345 then (q == 197682802) else (if q < 197683406 then (q == 197683345) else (q == 197683406)))))))) else (if q < 197806578 then (if q < 197747028 then (if q < 197718179 then (if q < 197699914 then (if q < 197690071 then (if q < 197688421 then (q == 197683728) else (q == 197688421)) else (if q < 197690930 then (q == 197690071) else (if q < 197697155 then (q == 197690930) else (q == 197697155)))) else (if q < 197709326 then (if q < 197701704 then (q == 197699914) else (if q < 197704628 then (q == 197701704) else (q == 197704628))) else (if q < 197716502 then (q == 197709326) else (if q < 197717202 then (q == 197716502) else (q == 197717202))))) else (if q < 197728848 then (if q < 197723804 then (if q < 197718857 then (q == 197718179) else (if q < 197722584 then (q == 197718857) else (q == 197722584))) else (if q < 197725448 then (q == 197723804) else (if q < 197726554 then (q == 197725448) else (q == 197726554)))) else (if q < 197739121 then (if q < 197731057 then (q == 197728848) else (if q < 197739112 then (q == 197731057) else (q == 197739112))) else (if q < 197743749 then (q == 197739121) else (if q < 197744711 then (q == 197743749) else (q == 197744711)))))) else (if q < 197758672 then (if q < 197751565 then (if q < 197751186 then (if q < 197750873 then (q == 197747028) else (if q < 197750924 then (q == 197750873) else (q == 197750924))) else (if q < 197751211 then (q == 197751186) else (if q < 197751406 then (q == 197751211) else (q == 197751406)))) else (if q < 197753941 then (if q < 197752029 then (q == 197751565) else (if q < 197753810 then (q == 197752029) else (q == 197753810))) else (if q < 197754711 then (q == 197753941) else (if q < 197756921 then (q == 197754711) else (q == 197756921))))) else (if q < 197783740 then (if q < 197765108 then (if q < 197762637 then (q == 197758672) else (if q < 197763142 then (q == 197762637) else (q == 197763142))) else (if q < 197771195 then (q == 197765108) else (if q < 197782540 then (q == 197771195) else (q == 197782540)))) else (if q < 197799307 then (if q < 197795382 then (q == 197783740) else (if q < 197795531 then (q == 197795382) else (q == 197795531))) else (if q < 197801352 then (q == 197799307) else (if q < 197802651 then (q == 197801352) else (q == 197802651))))))) else (if q < 197894665 then (if q < 197844645 then (if q < 197827855 then (if q < 197826528 then (if q < 197808554 then (q == 197806578) else (if q < 197812242 then (q == 197808554) else (q == 197812242))) else (if q < 197826698 then (q == 197826528) else (if q < 197826988 then (q == 197826698) else (q == 197826988)))) else (if q < 197834826 then (if q < 197830982 then (q == 197827855) else (if q < 197831093 then (q == 197830982) else (q == 197831093))) else (if q < 197837246 then (q == 197834826) else (if q < 197837376 then (q == 197837246) else (q == 197837376))))) else (if q < 197863232 then (if q < 197854474 then (if q < 197845530 then (q == 197844645) else (if q < 197850801 then (q == 197845530) else (q == 197850801))) else (if q < 197855735 then (q == 197854474) else (if q < 197856745 then (q == 197855735) else (q == 197856745)))) else (if q < 197879327 then (if q < 197867863 then (q == 197863232) else (if q < 197869189 then (q == 197867863) else (q == 197869189))) else (if q < 197889986 then (q == 197879327) else (if q < 197893383 then (q == 197889986) else (q == 197893383)))))) else (if q < 197950057 then (if q < 197917121 then (if q < 197914867 then (if q < 197910702 then (q == 197894665) else (if q < 197913155 then (q == 197910702) else (q == 197913155))) else (if q < 197914878 then (q == 197914867) else (if q < 197916285 then (q == 197914878) else (q == 197916285)))) else (if q < 197928581 then (if q < 197919083 then (q == 197917121) else (if q < 197919187 then (q == 197919083) else (q == 197919187))) else (if q < 197940435 then (q == 197928581) else (if q < 197948606 then (q == 197940435) else (q == 197948606))))) else (if q < 197982429 then (if q < 197963306 then (if q < 197954564 then (q == 197950057) else (if q < 197954699 then (q == 197954564) else (q == 197954699))) else (if q < 197963381 then (q == 197963306) else (if q < 197964784 then (q == 197963381) else (q == 197964784)))) else (if q < 197990076 then (if q < 197984686 then (q == 197982429) else (if q < 197987940 then (q == 197984686) else (q == 197987940))) else (if q < 198000984 then (q == 197990076) else (if q < 198002111 then (q == 198000984) else (q == 198002111)))))))))) else (if q < 198282244 then (if q < 198192691 then (if q < 198164966 then (if q < 198066824 then (if q < 198013464 then (if q < 198010159 then (if q < 198009677 then (if q < 198009626 then (q == 198002485) else (q == 198009626)) else (if q < 198009735 then (q == 198009677) else (if q < 198009964 then (q == 198009735) else (q == 198009964)))) else (if q < 198012289 then (if q < 198010782 then (q == 198010159) else (if q < 198011104 then (q == 198010782) else (q == 198011104))) else (if q < 198012341 then (q == 198012289) else (if q < 198012563 then (q == 198012341) else (q == 198012563))))) else (if q < 198031767 then (if q < 198021390 then (if q < 198017425 then (q == 198013464) else (if q < 198019826 then (q == 198017425) else (q == 198019826))) else (if q < 198023861 then (q == 198021390) else (if q < 198029948 then (q == 198023861) else (q == 198029948)))) else (if q < 198043320 then (if q < 198037664 then (q == 198031767) else (if q < 198042493 then (q == 198037664) else (q == 198042493))) else (if q < 198058014 then (q == 198043320) else (if q < 198060105 then (q == 198058014) else (q == 198060105)))))) else (if q < 198109273 then (if q < 198085588 then (if q < 198072450 then (if q < 198067279 then (q == 198066824) else (if q < 198067307 then (q == 198067279) else (q == 198067307))) else (if q < 198073634 then (q == 198072450) else (if q < 198073761 then (q == 198073634) else (q == 198073761)))) else (if q < 198099919 then (if q < 198093579 then (q == 198085588) else (if q < 198094511 then (q == 198093579) else (q == 198094511))) else (if q < 198102201 then (q == 198099919) else (if q < 198104486 then (q == 198102201) else (q == 198104486))))) else (if q < 198125400 then (if q < 198115498 then (if q < 198111116 then (q == 198109273) else (if q < 198113489 then (q == 198111116) else (q == 198113489))) else (if q < 198119735 then (q == 198115498) else (if q < 198122286 then (q == 198119735) else (q == 198122286)))) else (if q < 198148856 then (if q < 198127942 then (q == 198125400) else (if q < 198135351 then (q == 198127942) else (q == 198135351))) else (if q < 198153870 then (q == 198148856) else (if q < 198164105 then (q == 198153870) else (q == 198164105))))))) else (if q < 198182243 then (if q < 198179276 then (if q < 198178794 then (if q < 198178514 then (if q < 198171908 then (q == 198164966) else (if q < 198178456 then (q == 198171908) else (q == 198178456))) else (if q < 198178565 then (q == 198178514) else (if q < 198178743 then (q == 198178565) else (q == 198178743)))) else (if q < 198178989 then (if q < 198178852 then (q == 198178794) else (if q < 198178938 then (q == 198178852) else (q == 198178938))) else (if q < 198179047 then (q == 198178989) else (if q < 198179092 then (q == 198179047) else (q == 198179092))))) else (if q < 198180094 then (if q < 198179612 then (if q < 198179404 then (q == 198179276) else (if q < 198179561 then (q == 198179404) else (q == 198179561))) else (if q < 198179670 then (q == 198179612) else (if q < 198179899 then (q == 198179670) else (q == 198179899)))) else (if q < 198181451 then (if q < 198181342 then (q == 198180094) else (if q < 198181393 then (q == 198181342) else (q == 198181393))) else (if q < 198181680 then (q == 198181451) else (if q < 198181875 then (q == 198181680) else (q == 198181875)))))) else (if q < 198186542 then (if q < 198183399 then (if q < 198182498 then (if q < 198182294 then (q == 198182243) else (if q < 198182352 then (q == 198182294) else (q == 198182352))) else (if q < 198182581 then (q == 198182498) else (if q < 198182776 then (q == 198182581) else (q == 198182776)))) else (if q < 198186204 then (if q < 198184448 then (q == 198183399) else (if q < 198185180 then (q == 198184448) else (q == 198185180))) else (if q < 198186255 then (q == 198186204) else (if q < 198186313 then (q == 198186255) else (q == 198186313))))) else (if q < 198190220 then (if q < 198189141 then (if q < 198186737 then (q == 198186542) else (if q < 198187360 then (q == 198186737) else (q == 198187360))) else (if q < 198190042 then (q == 198189141) else (if q < 198190169 then (q == 198190042) else (q == 198190169)))) else (if q < 198190702 then (if q < 198190278 then (q == 198190220) else (if q < 198190507 then (q == 198190278) else (q == 198190507))) else (if q < 198191325 then (q == 198190702) else (if q < 198192640 then (q == 198191325) else (q == 198192640)))))))) else (if q < 198229579 then (if q < 198206526 then (if q < 198198727 then (if q < 198193796 then (if q < 198192978 then (if q < 198192749 then (q == 198192691) else (q == 198192749)) else (if q < 198193106 then (q == 198192978) else (if q < 198193173 then (q == 198193106) else (q == 198193173)))) else (if q < 198196081 then (if q < 198194007 then (q == 198193796) else (if q < 198195577 then (q == 198194007) else (q == 198195577))) else (if q < 198196478 then (q == 198196081) else (if q < 198197968 then (q == 198196478) else (q == 198197968))))) else (if q < 198200439 then (if q < 198199065 then (if q < 198198778 then (q == 198198727) else (if q < 198198836 then (q == 198198778) else (q == 198198836))) else (if q < 198199260 then (q == 198199065) else (if q < 198199883 then (q == 198199260) else (q == 198199883)))) else (if q < 198202565 then (if q < 198200478 then (q == 198200439) else (if q < 198201664 then (q == 198200478) else (q == 198201664))) else (if q < 198204404 then (q == 198202565) else (if q < 198205510 then (q == 198204404) else (q == 198205510)))))) else (if q < 198214209 then (if q < 198211381 then (if q < 198210491 then (if q < 198206747 then (q == 198206526) else (if q < 198207359 then (q == 198206747) else (q == 198207359))) else (if q < 198211272 then (q == 198210491) else (if q < 198211323 then (q == 198211272) else (q == 198211323)))) else (if q < 198211994 then (if q < 198211610 then (q == 198211381) else (if q < 198211805 then (q == 198211610) else (q == 198211805))) else (if q < 198212428 then (q == 198211994) else (if q < 198212962 then (q == 198212428) else (q == 198212962))))) else (if q < 198225507 then (if q < 198219825 then (if q < 198215110 then (q == 198214209) else (if q < 198219071 then (q == 198215110) else (q == 198219071))) else (if q < 198221398 then (q == 198219825) else (if q < 198223036 then (q == 198221398) else (q == 198223036)))) else (if q < 198228993 then (if q < 198228884 then (q == 198225507) else (if q < 198228935 then (q == 198228884) else (q == 198228935))) else (if q < 198229222 then (q == 198228993) else (if q < 198229417 then (q == 198229222) else (q == 198229417))))))) else (if q < 198261751 then (if q < 198239023 then (if q < 198236137 then (if q < 198231821 then (if q < 198230040 then (q == 198229579) else (if q < 198231594 then (q == 198230040) else (q == 198231594))) else (if q < 198232722 then (q == 198231821) else (if q < 198236086 then (q == 198232722) else (q == 198236086)))) else (if q < 198236619 then (if q < 198236195 then (q == 198236137) else (if q < 198236424 then (q == 198236195) else (q == 198236424))) else (if q < 198236683 then (q == 198236619) else (if q < 198237242 then (q == 198236683) else (q == 198237242))))) else (if q < 198247633 then (if q < 198243119 then (if q < 198239924 then (q == 198239023) else (if q < 198240648 then (q == 198239924) else (q == 198240648))) else (if q < 198243885 then (q == 198243119) else (if q < 198247040 then (q == 198243885) else (q == 198247040)))) else (if q < 198250321 then (if q < 198247850 then (q == 198247633) else (if q < 198249206 then (q == 198247850) else (q == 198249206))) else (if q < 198252998 then (q == 198250321) else (if q < 198256408 then (q == 198252998) else (q == 198256408)))))) else (if q < 198268953 then (if q < 198263151 then (if q < 198262467 then (if q < 198262358 then (q == 198261751) else (if q < 198262409 then (q == 198262358) else (q == 198262409))) else (if q < 198262696 then (q == 198262467) else (if q < 198262891 then (q == 198262696) else (q == 198262891)))) else (if q < 198265479 then (if q < 198263514 then (q == 198263151) else (if q < 198265295 then (q == 198263514) else (q == 198265295))) else (if q < 198266196 then (q == 198265479) else (if q < 198266856 then (q == 198266196) else (q == 198266856))))) else (if q < 198279307 then (if q < 198274122 then (if q < 198270157 then (q == 198268953) else (if q < 198271042 then (q == 198270157) else (q == 198271042))) else (if q < 198276593 then (q == 198274122) else (if q < 198277607 then (q == 198276593) else (q == 198277607)))) else (if q < 198279645 then (if q < 198279358 then (q == 198279307) else (if q < 198279416 then (q == 198279358) else (q == 198279416))) else (if q < 198279840 then (q == 198279645) else (if q < 198280463 then (q == 198279840) else (q == 198280463))))))))) else (if q < 198409005 then (if q < 198329786 then (if q < 198297059 then (if q < 198287106 then (if q < 198284386 then (if q < 198283145 then (if q < 198282680 then (q == 198282244) else (q == 198282680)) else (if q < 198284277 then (q == 198283145) else (if q < 198284328 then (q == 198284277) else (q == 198284328)))) else (if q < 198284810 then (if q < 198284448 then (q == 198284386) else (if q < 198284615 then (q == 198284448) else (q == 198284615))) else (if q < 198285433 then (q == 198284810) else (if q < 198286565 then (q == 198285433) else (q == 198286565))))) else (if q < 198295225 then (if q < 198291071 then (if q < 198287214 then (q == 198287106) else (if q < 198288115 then (q == 198287214) else (q == 198288115))) else (if q < 198292076 then (q == 198291071) else (if q < 198293542 then (q == 198292076) else (q == 198293542)))) else (if q < 198296772 then (if q < 198296041 then (q == 198295225) else (if q < 198296721 then (q == 198296041) else (q == 198296721))) else (if q < 198296830 then (q == 198296772) else (if q < 198297028 then (q == 198296830) else (q == 198297028)))))) else (if q < 198308485 then (if q < 198299629 then (if q < 198298512 then (if q < 198297254 then (q == 198297059) else (if q < 198297877 then (q == 198297254) else (q == 198297877))) else (if q < 198298745 then (q == 198298512) else (if q < 198299277 then (q == 198298745) else (q == 198299277)))) else (if q < 198302073 then (if q < 198299658 then (q == 198299629) else (if q < 198300559 then (q == 198299658) else (q == 198300559))) else (if q < 198304520 then (q == 198302073) else (if q < 198304599 then (q == 198304520) else (q == 198304599))))) else (if q < 198317043 then (if q < 198312603 then (if q < 198310956 then (q == 198308485) else (if q < 198312174 then (q == 198310956) else (q == 198312174))) else (if q < 198312837 then (q == 198312603) else (if q < 198316854 then (q == 198312837) else (q == 198316854)))) else (if q < 198320905 then (if q < 198317144 then (q == 198317043) else (if q < 198320039 then (q == 198317144) else (q == 198320039))) else (if q < 198328671 then (q == 198320905) else (if q < 198329588 then (q == 198328671) else (q == 198329588))))))) else (if q < 198361009 then (if q < 198341958 then (if q < 198340687 then (if q < 198336988 then (if q < 198333153 then (q == 198329786) else (if q < 198334756 then (q == 198333153) else (q == 198334756))) else (if q < 198339022 then (q == 198336988) else (if q < 198340422 then (q == 198339022) else (q == 198340422)))) else (if q < 198341025 then (if q < 198340738 then (q == 198340687) else (if q < 198340796 then (q == 198340738) else (q == 198340796))) else (if q < 198341220 then (q == 198341025) else (if q < 198341843 then (q == 198341220) else (q == 198341843))))) else (if q < 198348486 then (if q < 198344865 then (if q < 198343624 then (q == 198341958) else (if q < 198344525 then (q == 198343624) else (q == 198344525))) else (if q < 198347200 then (q == 198344865) else (if q < 198348276 then (q == 198347200) else (q == 198348276)))) else (if q < 198353264 then (if q < 198350027 then (q == 198348486) else (if q < 198352451 then (q == 198350027) else (q == 198352451))) else (if q < 198354402 then (q == 198353264) else (if q < 198354922 then (q == 198354402) else (q == 198354922)))))) else (if q < 198379075 then (if q < 198376189 then (if q < 198373452 then (if q < 198363260 then (q == 198361009) else (if q < 198368230 then (q == 198363260) else (q == 198368230))) else (if q < 198373554 then (q == 198373452) else (if q < 198376138 then (q == 198373554) else (q == 198376138)))) else (if q < 198376671 then (if q < 198376247 then (q == 198376189) else (if q < 198376476 then (q == 198376247) else (q == 198376476))) else (if q < 198377294 then (q == 198376671) else (if q < 198378488 then (q == 198377294) else (q == 198378488))))) else (if q < 198390373 then (if q < 198385179 then (if q < 198379976 then (q == 198379075) else (if q < 198383937 then (q == 198379976) else (q == 198383937))) else (if q < 198386352 then (q == 198385179) else (if q < 198387902 then (q == 198386352) else (q == 198387902)))) else (if q < 198397623 then (if q < 198391166 then (q == 198390373) else (if q < 198396460 then (q == 198391166) else (q == 198396460))) else (if q < 198398368 then (q == 198397623) else (if q < 198402593 then (q == 198398368) else (q == 198402593)))))))) else (if q < 198496137 then (if q < 198460091 then (if q < 198441446 then (if q < 198439821 then (if q < 198424640 then (if q < 198413352 then (q == 198409005) else (q == 198413352)) else (if q < 198426617 then (q == 198424640) else (if q < 198433819 then (q == 198426617) else (q == 198433819)))) else (if q < 198440159 then (if q < 198439872 then (q == 198439821) else (if q < 198439930 then (q == 198439872) else (q == 198439930))) else (if q < 198440354 then (q == 198440159) else (if q < 198440977 then (q == 198440354) else (q == 198440977))))) else (if q < 198447620 then (if q < 198443201 then (if q < 198441589 then (q == 198441446) else (if q < 198442758 then (q == 198441589) else (q == 198442758))) else (if q < 198443659 then (q == 198443201) else (if q < 198446559 then (q == 198443659) else (q == 198446559)))) else (if q < 198454834 then (if q < 198448375 then (q == 198447620) else (if q < 198454056 then (q == 198448375) else (q == 198454056))) else (if q < 198459003 then (q == 198454834) else (if q < 198459161 then (q == 198459003) else (q == 198459161)))))) else (if q < 198488934 then (if q < 198478578 then (if q < 198476300 then (if q < 198460143 then (q == 198460091) else (if q < 198472688 then (q == 198460143) else (q == 198472688))) else (if q < 198477040 then (q == 198476300) else (if q < 198478206 then (q == 198477040) else (q == 198478206)))) else (if q < 198482010 then (if q < 198478854 then (q == 198478578) else (if q < 198479393 then (q == 198478854) else (q == 198479393))) else (if q < 198483569 then (q == 198482010) else (if q < 198488364 then (q == 198483569) else (q == 198488364))))) else (if q < 198492637 then (if q < 198492299 then (if q < 198490300 then (q == 198488934) else (if q < 198490641 then (q == 198490300) else (q == 198490641))) else (if q < 198492350 then (q == 198492299) else (if q < 198492408 then (q == 198492350) else (q == 198492408)))) else (if q < 198493683 then (if q < 198492832 then (q == 198492637) else (if q < 198493455 then (q == 198492832) else (q == 198493455))) else (if q < 198494454 then (q == 198493683) else (if q < 198495236 then (q == 198494454) else (q == 198495236))))))) else (if q < 198550204 then (if q < 198535928 then (if q < 198506534 then (if q < 198500098 then (if q < 198496951 then (q == 198496137) else (if q < 198497502 then (q == 198496951) else (q == 198497502))) else (if q < 198500749 then (q == 198500098) else (if q < 198504063 then (q == 198500749) else (q == 198504063)))) else (if q < 198525166 then (if q < 198512621 then (q == 198506534) else (if q < 198523774 then (q == 198512621) else (q == 198523774))) else (if q < 198532030 then (q == 198525166) else (if q < 198535436 then (q == 198532030) else (q == 198535436))))) else (if q < 198547267 then (if q < 198540723 then (if q < 198538420 then (q == 198535928) else (if q < 198538988 then (q == 198538420) else (q == 198538988))) else (if q < 198542778 then (q == 198540723) else (if q < 198545693 then (q == 198542778) else (q == 198545693)))) else (if q < 198547800 then (if q < 198547318 then (q == 198547267) else (if q < 198547605 then (q == 198547318) else (q == 198547605))) else (if q < 198548423 then (q == 198547800) else (if q < 198549980 then (q == 198548423) else (q == 198549980)))))) else (if q < 198576252 then (if q < 198561502 then (if q < 198555781 then (if q < 198551105 then (q == 198550204) else (if q < 198555066 then (q == 198551105) else (q == 198555066))) else (if q < 198558137 then (q == 198555781) else (if q < 198559031 then (q == 198558137) else (q == 198559031)))) else (if q < 198569538 then (if q < 198564998 then (q == 198561502) else (if q < 198567589 then (q == 198564998) else (q == 198567589))) else (if q < 198569742 then (q == 198569538) else (if q < 198575971 then (q == 198569742) else (q == 198575971))))) else (if q < 198586133 then (if q < 198580134 then (if q < 198577126 then (q == 198576252) else (if q < 198579658 then (q == 198577126) else (q == 198579658))) else (if q < 198585381 then (q == 198580134) else (if q < 198585963 then (q == 198585381) else (q == 198585963)))) else (if q < 198598171 then (if q < 198597746 then (q == 198586133) else (if q < 198597775 then (q == 198597746) else (q == 198597775))) else (if q < 198599244 then (q == 198598171) else (if q < 198602103 then (q == 198599244) else (q == 198602103)))))))))))
private def positives : List ℕ := [197254536,197256605,197750982,197935850,198237905,198380674,198430227,198451585,198547376]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def lowFrozen : List ℕ := eval% lowValues 196898389 198602359
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def lowEq : lowValues 196898389 198602359=lowFrozen := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def classifiesLow : lowFrozen.all (fun q => positives.contains q || lowHit q)=true := by
  decide +kernel

private theorem no_extra (k q : ℕ) (lo : 196898389≤q) (hi : q<198602359) (hL : low q)
    (hH : ∃ a ∈ (List.range 51).sublistsLen k, ∃ b ∈ (List.range' 51 17).sublistsLen k,
      q = 156659319 + (a.map (fun i => v 50-v i)).sum + (b.map (fun i => v i-v 50)).sum)
    (safe : (outputs k (clipped ups k 0 41943040)).all (fun q => !lowHit q)=true) :
    q∈positives := by
  have point := (low_mem 196898389 198602359 q (by decide)).mpr ⟨⟨lo,hi⟩,hL⟩
  rw [lowEq] at point
  have recorded := List.all_eq_true.mp classifiesLow q point
  have seen := in_outputs k q lo hi hH
  have misses := List.all_eq_true.mp safe q seen
  cases bit : lowHit q with
  | false =>
    apply List.contains_iff_mem.mp
    simpa only [bit,Bool.or_false] using recorded
  | true => simp [bit] at misses


private def u3part0 : List ℕ := [40102431,33799001,41633893,40621505,38654514,32351084,40886358,39873970,37906979,31603549,27621037,40579697,41660373,39576564,38564176,36597185,30293755,40912838,38829029,37816641,35849650,29546220,25563708,39464921,37381112,36368724,34401733,28098303,24115791]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part0 : (outputs 3 u3part0).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part1 : List ℕ := [23368256,41890579,39923588,41004264,38920455,37908067,35941076,29637646,40256729,38172920,37160532,35193541,28890111,24907599,38808812,36725003,35712615,33745624,27442194]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part1 : (outputs 3 u3part1).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part2 : List ℕ := [23459682,22712147,36751483,34667674,33655286,31688295,25384865]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part2 : (outputs 3 u3part2).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part3 : List ℕ := [21402353,20654818]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part3 : (outputs 3 u3part3).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part4 : List ℕ := [19206901,41020618,40008230,38041239,39121915,37038106,36025718,34058727,27755297,38374380,36290571,35278183,33311192,27007762]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part4 : (outputs 3 u3part4).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part5 : List ℕ := [23025250,36926463,34842654,33830266,31863275,25559845,21577333]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part5 : (outputs 3 u3part5).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part6 : List ℕ := [20829798,34869134,32785325,31772937,29805946,23502516]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part6 : (outputs 3 u3part6).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part7 : List ℕ := [19520004,18772469]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part7 : (outputs 3 u3part7).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part8 : List ℕ := [17324552,34213025,32129216,31116828,29149837]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part8 : (outputs 3 u3part8).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part9 : List ℕ := [22846407,18863895]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part9 : (outputs 3 u3part9).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part10 : List ℕ := [18116360]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part10 : (outputs 3 u3part10).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part11 : List ℕ := [16668443]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part11 : (outputs 3 u3part11).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part12 : List ℕ := [14611114,41346593,39262784,38250396,36283405,37364081,35280272,34267884]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part12 : (outputs 3 u3part12).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part13 : List ℕ := [32300893,25997463,36616546,34532737,33520349,31553358,25249928,21267416,35168629,33084820,32072432,30105441]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part13 : (outputs 3 u3part13).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part14 : List ℕ := [23802011,19819499]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part14 : (outputs 3 u3part14).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part15 : List ℕ := [19071964,41051190,33111300,31027491,30015103,28048112,21744682]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part15 : (outputs 3 u3part15).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part16 : List ℕ := [17762170]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part16 : (outputs 3 u3part16).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part17 : List ℕ := [17014635]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part17 : (outputs 3 u3part17).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part18 : List ℕ := [15566718,40395081,32455191,30371382,29358994,27392003]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part18 : (outputs 3 u3part18).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part19 : List ℕ := [21088573]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part19 : (outputs 3 u3part19).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part20 : List ℕ := [17106061]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part20 : (outputs 3 u3part20).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part21 : List ℕ := [16358526]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part21 : (outputs 3 u3part21).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part22 : List ℕ := [14910609]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part22 : (outputs 3 u3part22).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part23 : List ℕ := [12853280]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part23 : (outputs 3 u3part23).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part24 : List ℕ := [38512732,30572842,28489033,27476645,25509654,19206224]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part24 : (outputs 3 u3part24).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part25 : List ℕ := [15223712]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part25 : (outputs 3 u3part25).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part26 : List ℕ := [14476177]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part26 : (outputs 3 u3part26).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part27 : List ℕ := [13028260]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part27 : (outputs 3 u3part27).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part28 : List ℕ := [10970931]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part28 : (outputs 3 u3part28).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part29 : List ℕ := [10314822]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part29 : (outputs 3 u3part29).all (fun q => !lowHit q)=true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def upperEq3 : clipped ups 3 0 41943040 = u3part0 ++ (u3part1 ++ (u3part2 ++ (u3part3 ++ (u3part4 ++ (u3part5 ++ (u3part6 ++ (u3part7 ++ (u3part8 ++ (u3part9 ++ (u3part10 ++ (u3part11 ++ (u3part12 ++ (u3part13 ++ (u3part14 ++ (u3part15 ++ (u3part16 ++ (u3part17 ++ (u3part18 ++ (u3part19 ++ (u3part20 ++ (u3part21 ++ (u3part22 ++ (u3part23 ++ (u3part24 ++ (u3part25 ++ (u3part26 ++ (u3part27 ++ (u3part28 ++ (u3part29))))))))))))))))))))))))))))) := by
  decide +kernel

private theorem finalSafe3 : (outputs 3 (clipped ups 3 0 41943040)).all
    (fun q => !lowHit q)=true := by
  rw [upperEq3]
  simp only [outputs_append,List.all_append,clean3part0, clean3part1, clean3part2, clean3part3, clean3part4, clean3part5, clean3part6, clean3part7, clean3part8, clean3part9, clean3part10, clean3part11, clean3part12, clean3part13, clean3part14, clean3part15, clean3part16, clean3part17, clean3part18, clean3part19, clean3part20, clean3part21, clean3part22, clean3part23, clean3part24, clean3part25, clean3part26, clean3part27, clean3part28, clean3part29,Bool.and_self]

set_option maxRecDepth 10000 in
private theorem result : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H3 := by
  intro q lo hi low k lower upper high
  have rank : k=3 := by omega
  subst k
  exact no_extra 3 q lo hi low high finalSafe3

end Sparse148Arithmetic

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H3 := Sparse148Arithmetic.result
