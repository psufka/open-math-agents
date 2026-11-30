import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
    (clipped downs k (205208119-(156659319+u)) (206990967-(156659319+u))).map (fun d => 156659319+d+u))

private theorem in_outputs (k q : ℕ) (lo : 205208119≤q) (hi : q<206990967)
    (h : ∃ a ∈ (List.range 51).sublistsLen k, ∃ b ∈ (List.range' 51 17).sublistsLen k,
      q = 156659319 + (a.map (fun i => v 50-v i)).sum + (b.map (fun i => v i-v 50)).sum) :
    q∈outputs k (clipped ups k 0 50331648) := by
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

private def lowHit (q : ℕ) : Bool := (if q < 206271972 then (if q < 205699432 then (if q < 205508048 then (if q < 205358760 then (if q < 205268065 then (if q < 205236312 then (if q < 205223498 then (if q < 205212769 then (q == 205211976) else (if q < 205218669 then (q == 205212769) else (q == 205218669))) else (if q < 205232614 then (if q < 205232008 then (q == 205223498) else (q == 205232008)) else (if q < 205233793 then (q == 205232614) else (q == 205233793)))) else (if q < 205239783 then (if q < 205238016 then (q == 205236312) else (if q < 205238716 then (q == 205238016) else (q == 205238716))) else (if q < 205258880 then (if q < 205253420 then (q == 205239783) else (q == 205253420)) else (if q < 205264847 then (q == 205258880) else (q == 205264847))))) else (if q < 205308358 then (if q < 205279070 then (if q < 205272423 then (q == 205268065) else (if q < 205273423 then (q == 205272423) else (q == 205273423))) else (if q < 205296308 then (if q < 205279381 then (q == 205279070) else (q == 205279381)) else (if q < 205298460 then (q == 205296308) else (q == 205298460)))) else (if q < 205316986 then (if q < 205312053 then (if q < 205311105 then (q == 205308358) else (q == 205311105)) else (if q < 205314417 then (q == 205312053) else (q == 205314417))) else (if q < 205331748 then (if q < 205322346 then (q == 205316986) else (q == 205322346)) else (if q < 205334840 then (q == 205331748) else (q == 205334840)))))) else (if q < 205438853 then (if q < 205401515 then (if q < 205371327 then (if q < 205358980 then (q == 205358760) else (if q < 205362779 then (q == 205358980) else (q == 205362779))) else (if q < 205397291 then (if q < 205380950 then (q == 205371327) else (q == 205380950)) else (if q < 205399107 then (q == 205397291) else (q == 205399107)))) else (if q < 205416570 then (if q < 205408337 then (if q < 205405622 then (q == 205401515) else (q == 205405622)) else (if q < 205413970 then (q == 205408337) else (q == 205413970))) else (if q < 205427399 then (if q < 205426934 then (q == 205416570) else (q == 205426934)) else (if q < 205428010 then (q == 205427399) else (q == 205428010))))) else (if q < 205465418 then (if q < 205441607 then (if q < 205439194 then (q == 205438853) else (if q < 205439815 then (q == 205439194) else (q == 205439815))) else (if q < 205450185 then (if q < 205445340 then (q == 205441607) else (q == 205445340)) else (if q < 205463496 then (q == 205450185) else (q == 205463496)))) else (if q < 205484895 then (if q < 205480076 then (if q < 205479447 then (q == 205465418) else (q == 205479447)) else (if q < 205480247 then (q == 205480076) else (q == 205480247))) else (if q < 205503907 then (if q < 205490089 then (q == 205484895) else (q == 205490089)) else (if q < 205506592 then (q == 205503907) else (q == 205506592))))))) else (if q < 205594653 then (if q < 205538939 then (if q < 205531191 then (if q < 205515317 then (if q < 205511613 then (q == 205508048) else (if q < 205515006 then (q == 205511613) else (q == 205515006))) else (if q < 205527301 then (if q < 205515540 then (q == 205515317) else (q == 205515540)) else (if q < 205531140 then (q == 205527301) else (q == 205531140)))) else (if q < 205532296 then (if q < 205531478 then (if q < 205531249 then (q == 205531191) else (q == 205531249)) else (if q < 205531673 then (q == 205531478) else (q == 205531673))) else (if q < 205534978 then (if q < 205534077 then (q == 205532296) else (q == 205534077)) else (if q < 205537898 then (q == 205534978) else (q == 205537898))))) else (if q < 205581619 then (if q < 205545375 then (if q < 205539284 then (q == 205538939) else (if q < 205542904 then (q == 205539284) else (q == 205542904))) else (if q < 205564007 then (if q < 205551462 then (q == 205545375) else (q == 205551462)) else (if q < 205567054 then (q == 205564007) else (q == 205567054)))) else (if q < 205591697 then (if q < 205588821 then (if q < 205588287 then (q == 205581619) else (q == 205588287)) else (if q < 205589575 then (q == 205588821) else (q == 205589575))) else (if q < 205594366 then (if q < 205594315 then (q == 205591697) else (q == 205594315)) else (if q < 205594424 then (q == 205594366) else (q == 205594424)))))) else (if q < 205637012 then (if q < 205606079 then (if q < 205597252 then (if q < 205594848 then (q == 205594653) else (if q < 205595471 then (q == 205594848) else (q == 205595471))) else (if q < 205599491 then (if q < 205598153 then (q == 205597252) else (q == 205598153)) else (if q < 205602114 then (q == 205599491) else (q == 205602114)))) else (if q < 205615093 then (if q < 205612100 then (if q < 205608550 then (q == 205606079) else (q == 205608550)) else (if q < 205614637 then (q == 205612100) else (q == 205614637))) else (if q < 205627182 then (if q < 205616487 then (q == 205615093) else (q == 205616487)) else (if q < 205628236 then (q == 205627182) else (q == 205628236))))) else (if q < 205657301 then (if q < 205648117 then (if q < 205640364 then (q == 205637012) else (if q < 205644794 then (q == 205640364) else (q == 205644794))) else (if q < 205651996 then (if q < 205649456 then (q == 205648117) else (q == 205649456)) else (if q < 205653101 then (q == 205651996) else (q == 205653101)))) else (if q < 205681045 then (if q < 205677418 then (if q < 205658481 then (q == 205657301) else (q == 205658481)) else (if q < 205678268 then (q == 205677418) else (q == 205678268))) else (if q < 205693422 then (if q < 205682338 then (q == 205681045) else (q == 205682338)) else (if q < 205696810 then (q == 205693422) else (q == 205696810)))))))) else (if q < 205997904 then (if q < 205818501 then (if q < 205778620 then (if q < 205744433 then (if q < 205724605 then (if q < 205700187 then (q == 205699432) else (if q < 205712631 then (q == 205700187) else (q == 205712631))) else (if q < 205728873 then (if q < 205728170 then (q == 205724605) else (q == 205728170)) else (if q < 205739984 then (q == 205728873) else (q == 205739984)))) else (if q < 205756597 then (if q < 205749686 then (if q < 205744908 then (q == 205744433) else (q == 205744908)) else (if q < 205753778 then (q == 205749686) else (q == 205753778))) else (if q < 205769945 then (if q < 205760872 then (q == 205756597) else (q == 205760872)) else (if q < 205777334 then (q == 205769945) else (q == 205777334))))) else (if q < 205792556 then (if q < 205786054 then (if q < 205779595 then (q == 205778620) else (if q < 205779945 then (q == 205779595) else (q == 205779945))) else (if q < 205789747 then (if q < 205789608 then (q == 205786054) else (q == 205789608)) else (if q < 205792048 then (q == 205789747) else (q == 205792048)))) else (if q < 205809369 then (if q < 205798622 then (if q < 205796651 then (q == 205792556) else (q == 205796651)) else (if q < 205806111 then (q == 205798622) else (q == 205806111))) else (if q < 205810613 then (if q < 205810194 then (q == 205809369) else (q == 205810194)) else (if q < 205816550 then (q == 205810613) else (q == 205816550)))))) else (if q < 205908841 then (if q < 205874778 then (if q < 205833273 then (if q < 205823587 then (q == 205818501) else (if q < 205823649 then (q == 205823587) else (q == 205823649))) else (if q < 205854757 then (if q < 205835427 then (q == 205833273) else (q == 205835427)) else (if q < 205855731 then (q == 205854757) else (q == 205855731)))) else (if q < 205891216 then (if q < 205884053 then (if q < 205875162 then (q == 205874778) else (q == 205875162)) else (if q < 205889839 then (q == 205884053) else (q == 205889839))) else (if q < 205894787 then (if q < 205892070 then (q == 205891216) else (q == 205892070)) else (if q < 205900002 then (q == 205894787) else (q == 205900002))))) else (if q < 205953673 then (if q < 205922387 then (if q < 205921776 then (q == 205908841) else (if q < 205921874 then (q == 205921776) else (q == 205921874))) else (if q < 205952417 then (if q < 205939798 then (q == 205922387) else (q == 205939798)) else (if q < 205953341 then (q == 205952417) else (q == 205953341)))) else (if q < 205986923 then (if q < 205973293 then (if q < 205964715 then (q == 205953673) else (q == 205964715)) else (if q < 205976348 then (q == 205973293) else (q == 205976348))) else (if q < 205987477 then (if q < 205987349 then (q == 205986923) else (q == 205987349)) else (if q < 205989714 then (q == 205987477) else (q == 205989714))))))) else (if q < 206193809 then (if q < 206077295 then (if q < 206013270 then (if q < 206009694 then (if q < 206000092 then (q == 205997904) else (if q < 206009383 then (q == 206000092) else (q == 206009383))) else (if q < 206010251 then (if q < 206010245 then (q == 206009694) else (q == 206010245)) else (if q < 206012382 then (q == 206010251) else (q == 206012382)))) else (if q < 206056949 then (if q < 206015132 then (if q < 206013895 then (q == 206013270) else (q == 206013895)) else (if q < 206027890 then (q == 206015132) else (q == 206027890))) else (if q < 206065318 then (if q < 206060876 then (q == 206056949) else (q == 206060876)) else (if q < 206075241 then (q == 206065318) else (q == 206075241))))) else (if q < 206154258 then (if q < 206101172 then (if q < 206087162 then (q == 206077295) else (if q < 206089970 then (q == 206087162) else (q == 206089970))) else (if q < 206125775 then (if q < 206119289 then (q == 206101172) else (q == 206119289)) else (if q < 206148079 then (q == 206125775) else (q == 206148079)))) else (if q < 206180529 then (if q < 206174681 then (if q < 206156661 then (q == 206154258) else (q == 206156661)) else (if q < 206177823 then (q == 206174681) else (q == 206177823))) else (if q < 206182464 then (if q < 206181140 then (q == 206180529) else (q == 206181140)) else (if q < 206188263 then (q == 206182464) else (q == 206188263)))))) else (if q < 206253650 then (if q < 206244396 then (if q < 206210494 then (if q < 206194072 then (q == 206193809) else (if q < 206205699 then (q == 206194072) else (q == 206205699))) else (if q < 206239428 then (if q < 206238635 then (q == 206210494) else (q == 206238635)) else (if q < 206243172 then (q == 206239428) else (q == 206243172)))) else (if q < 206252545 then (if q < 206249831 then (if q < 206246181 then (q == 206244396) else (q == 206246181)) else (if q < 206251355 then (q == 206249831) else (q == 206251355))) else (if q < 206252832 then (if q < 206252603 then (q == 206252545) else (q == 206252603)) else (if q < 206253027 then (q == 206252832) else (q == 206253027))))) else (if q < 206264258 then (if q < 206255431 then (if q < 206255204 then (q == 206253650) else (if q < 206255282 then (q == 206255204) else (q == 206255282))) else (if q < 206256744 then (if q < 206256332 then (q == 206255431) else (q == 206256332)) else (if q < 206260293 then (q == 206256744) else (q == 206260293)))) else (if q < 206268447 then (if q < 206268136 then (if q < 206266729 then (q == 206264258) else (q == 206266729)) else (if q < 206268209 then (q == 206268136) else (q == 206268209))) else (if q < 206271863 then (if q < 206271048 then (q == 206268447) else (q == 206271048)) else (if q < 206271914 then (q == 206271863) else (q == 206271914))))))))) else (if q < 206538128 then (if q < 206387671 then (if q < 206357718 then (if q < 206292185 then (if q < 206275701 then (if q < 206272816 then (if q < 206272201 then (q == 206271972) else (if q < 206272396 then (q == 206272201) else (q == 206272396))) else (if q < 206273669 then (if q < 206273019 then (q == 206272816) else (q == 206273019)) else (if q < 206274800 then (q == 206273669) else (q == 206274800)))) else (if q < 206283627 then (if q < 206281061 then (if q < 206279662 then (q == 206275701) else (q == 206279662)) else (if q < 206281679 then (q == 206281061) else (q == 206281679))) else (if q < 206286098 then (if q < 206285361 then (q == 206283627) else (q == 206285361)) else (if q < 206287239 then (q == 206286098) else (q == 206287239))))) else (if q < 206326242 then (if q < 206302770 then (if q < 206297405 then (q == 206292185) else (if q < 206297564 then (q == 206297405) else (q == 206297564))) else (if q < 206310175 then (if q < 206304730 then (q == 206302770) else (q == 206304730)) else (if q < 206322342 then (q == 206310175) else (q == 206322342)))) else (if q < 206336447 then (if q < 206329804 then (if q < 206329544 then (q == 206326242) else (q == 206329544)) else (if q < 206335212 then (q == 206329804) else (q == 206335212))) else (if q < 206355816 then (if q < 206355677 then (q == 206336447) else (q == 206355677)) else (if q < 206357667 then (q == 206355816) else (q == 206357667)))))) else (if q < 206368140 then (if q < 206361505 then (if q < 206358200 then (if q < 206357776 then (q == 206357718) else (if q < 206358005 then (q == 206357776) else (q == 206358005))) else (if q < 206358823 then (if q < 206358366 then (q == 206358200) else (q == 206358366)) else (if q < 206360604 then (q == 206358823) else (q == 206360604)))) else (if q < 206365466 then (if q < 206365254 then (if q < 206365203 then (q == 206361505) else (q == 206365203)) else (if q < 206365312 then (q == 206365254) else (q == 206365312))) else (if q < 206365736 then (if q < 206365541 then (q == 206365466) else (q == 206365541)) else (if q < 206366359 then (q == 206365736) else (q == 206366359))))) else (if q < 206377735 then (if q < 206370810 then (if q < 206369041 then (q == 206368140) else (if q < 206369431 then (q == 206369041) else (q == 206369431))) else (if q < 206373002 then (if q < 206371902 then (q == 206370810) else (q == 206371902)) else (if q < 206376967 then (q == 206373002) else (q == 206376967)))) else (if q < 206380714 then (if q < 206378430 then (if q < 206377989 then (q == 206377735) else (q == 206377989)) else (if q < 206379438 then (q == 206378430) else (q == 206379438))) else (if q < 206385525 then (if q < 206382669 then (q == 206380714) else (q == 206382669)) else (if q < 206386919 then (q == 206385525) else (q == 206386919))))))) else (if q < 206469596 then (if q < 206437564 then (if q < 206414776 then (if q < 206393338 then (if q < 206390179 then (q == 206387671) else (if q < 206390534 then (q == 206390179) else (q == 206390534))) else (if q < 206399799 then (if q < 206398070 then (q == 206393338) else (q == 206398070)) else (if q < 206408146 then (q == 206399799) else (q == 206408146)))) else (if q < 206434145 then (if q < 206415682 then (if q < 206415348 then (q == 206414776) else (q == 206415348)) else (if q < 206422884 then (q == 206415682) else (q == 206422884))) else (if q < 206437277 then (if q < 206437226 then (q == 206434145) else (q == 206437226)) else (if q < 206437335 then (q == 206437277) else (q == 206437335))))) else (if q < 206448990 then (if q < 206440163 then (if q < 206437759 then (q == 206437564) else (if q < 206438382 then (q == 206437759) else (q == 206438382))) else (if q < 206441620 then (if q < 206441064 then (q == 206440163) else (q == 206441064)) else (if q < 206445025 then (q == 206441620) else (q == 206445025)))) else (if q < 206451686 then (if q < 206450227 then (if q < 206449156 then (q == 206448990) else (q == 206449156)) else (if q < 206451461 then (q == 206450227) else (q == 206451461))) else (if q < 206457548 then (if q < 206452562 then (q == 206451686) else (q == 206452562)) else (if q < 206463539 then (q == 206457548) else (q == 206463539)))))) else (if q < 206491140 then (if q < 206481595 then (if q < 206475983 then (if q < 206470093 then (q == 206469596) else (if q < 206471075 then (q == 206470093) else (q == 206471075))) else (if q < 206481308 then (if q < 206481257 then (q == 206475983) else (q == 206481257)) else (if q < 206481366 then (q == 206481308) else (q == 206481366)))) else (if q < 206484194 then (if q < 206483519 then (if q < 206481790 then (q == 206481595) else (q == 206481790)) else (if q < 206484091 then (q == 206483519) else (q == 206484091))) else (if q < 206487705 then (if q < 206485095 then (q == 206484194) else (q == 206485095)) else (if q < 206489056 then (q == 206487705) else (q == 206489056))))) else (if q < 206513910 then (if q < 206495492 then (if q < 206493021 then (q == 206491140) else (if q < 206494907 then (q == 206493021) else (q == 206494907))) else (if q < 206501579 then (if q < 206499714 then (q == 206495492) else (q == 206499714)) else (if q < 206507647 then (q == 206501579) else (q == 206507647)))) else (if q < 206521684 then (if q < 206519949 then (if q < 206514124 then (q == 206513910) else (q == 206514124)) else (if q < 206521179 then (q == 206519949) else (q == 206521179))) else (if q < 206531736 then (if q < 206527485 then (q == 206521684) else (q == 206527485)) else (if q < 206533279 then (q == 206531736) else (q == 206533279)))))))) else (if q < 206779943 then (if q < 206666134 then (if q < 206612179 then (if q < 206562936 then (if q < 206543098 then (if q < 206538136 then (q == 206538128) else (if q < 206538938 then (q == 206538136) else (q == 206538938))) else (if q < 206555400 then (if q < 206543188 then (q == 206543098) else (q == 206543188)) else (if q < 206555542 then (q == 206555400) else (q == 206555542)))) else (if q < 206588557 then (if q < 206567963 then (if q < 206563832 then (q == 206562936) else (q == 206563832)) else (if q < 206587129 then (q == 206567963) else (q == 206587129))) else (if q < 206599573 then (if q < 206599508 then (q == 206588557) else (q == 206599508)) else (if q < 206601963 then (q == 206599573) else (q == 206601963))))) else (if q < 206626619 then (if q < 206619083 then (if q < 206614754 then (q == 206612179) else (if q < 206615066 then (q == 206614754) else (q == 206615066))) else (if q < 206621356 then (if q < 206620152 then (q == 206619083) else (q == 206620152)) else (if q < 206625743 then (q == 206621356) else (q == 206625743)))) else (if q < 206640725 then (if q < 206634959 then (if q < 206629402 then (q == 206626619) else (q == 206629402)) else (if q < 206637183 then (q == 206634959) else (q == 206637183))) else (if q < 206654222 then (if q < 206643539 then (q == 206640725) else (q == 206643539)) else (if q < 206664948 then (q == 206654222) else (q == 206664948)))))) else (if q < 206734065 then (if q < 206698642 then (if q < 206686069 then (if q < 206678241 then (q == 206666134) else (if q < 206678990 then (q == 206678241) else (q == 206678990))) else (if q < 206695510 then (if q < 206693320 then (q == 206686069) else (q == 206693320)) else (if q < 206696983 then (q == 206695510) else (q == 206696983)))) else (if q < 206719313 then (if q < 206716090 then (if q < 206705438 then (q == 206698642) else (q == 206705438)) else (if q < 206716153 then (q == 206716090) else (q == 206716153))) else (if q < 206721446 then (if q < 206721042 then (q == 206719313) else (q == 206721042)) else (if q < 206726529 then (q == 206721446) else (q == 206726529))))) else (if q < 206751120 then (if q < 206742673 then (if q < 206740558 then (q == 206734065) else (if q < 206740815 then (q == 206740558) else (q == 206740815))) else (if q < 206744208 then (if q < 206742844 then (q == 206742673) else (q == 206742844)) else (if q < 206746079 then (q == 206744208) else (q == 206746079)))) else (if q < 206766400 then (if q < 206758213 then (if q < 206754453 then (q == 206751120) else (q == 206754453)) else (if q < 206763578 then (q == 206758213) else (q == 206763578))) else (if q < 206770729 then (if q < 206770263 then (q == 206766400) else (q == 206770263)) else (if q < 206776145 then (q == 206770729) else (q == 206776145))))))) else (if q < 206879834 then (if q < 206826619 then (if q < 206799233 then (if q < 206791242 then (if q < 206782757 then (q == 206779943) else (if q < 206786299 then (q == 206782757) else (q == 206786299))) else (if q < 206798649 then (if q < 206794885 then (q == 206791242) else (q == 206794885)) else (if q < 206798778 then (q == 206798649) else (q == 206798778)))) else (if q < 206821351 then (if q < 206816384 then (if q < 206806088 then (q == 206799233) else (q == 206806088)) else (if q < 206818018 then (q == 206816384) else (q == 206818018))) else (if q < 206824506 then (if q < 206821388 then (q == 206821351) else (q == 206821388)) else (if q < 206826397 then (q == 206824506) else (q == 206826397))))) else (if q < 206876897 then (if q < 206842900 then (if q < 206834155 then (q == 206826619) else (if q < 206840643 then (q == 206834155) else (q == 206840643))) else (if q < 206860012 then (if q < 206850119 then (q == 206842900) else (q == 206850119)) else (if q < 206870801 then (q == 206860012) else (q == 206870801)))) else (if q < 206877430 then (if q < 206877006 then (if q < 206876948 then (q == 206876897) else (q == 206876948)) else (if q < 206877235 then (q == 206877006) else (q == 206877235))) else (if q < 206878134 then (if q < 206878053 then (q == 206877430) else (q == 206878053)) else (if q < 206878905 then (q == 206878134) else (q == 206878905)))))) else (if q < 206914832 then (if q < 206891132 then (if q < 206884160 then (if q < 206880735 then (q == 206879834) else (if q < 206882594 then (q == 206880735) else (q == 206882594))) else (if q < 206886770 then (if q < 206884696 then (q == 206884160) else (q == 206884696)) else (if q < 206888661 then (q == 206886770) else (q == 206888661)))) else (if q < 206903822 then (if q < 206897219 then (if q < 206892448 then (q == 206891132) else (q == 206892448)) else (if q < 206900884 then (q == 206897219) else (q == 206900884))) else (if q < 206909764 then (if q < 206906178 then (q == 206903822) else (q == 206906178)) else (if q < 206911358 then (q == 206909764) else (q == 206911358))))) else (if q < 206950209 then (if q < 206931848 then (if q < 206927376 then (q == 206914832) else (if q < 206928005 then (q == 206927376) else (q == 206928005))) else (if q < 206937011 then (if q < 206934578 then (q == 206931848) else (q == 206934578)) else (if q < 206945816 then (q == 206937011) else (q == 206945816)))) else (if q < 206960850 then (if q < 206952932 then (if q < 206951217 then (q == 206950209) else (q == 206951217)) else (if q < 206953352 then (q == 206952932) else (q == 206953352))) else (if q < 206983381 then (if q < 206982769 then (q == 206960850) else (q == 206982769)) else (if q < 206985517 then (q == 206983381) else (q == 206985517))))))))))
private def positives : List ℕ := [205300874,205376620,205392079,205602366,205963177,206063267,206140470,206252494,206302973,206375771,206386681,206482413,206565210,206860607,206964467]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def lowFrozen : List ℕ := eval% lowValues 205208119 206990967
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def lowEq : lowValues 205208119 206990967=lowFrozen := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def classifiesLow : lowFrozen.all (fun q => positives.contains q || lowHit q)=true := by
  decide +kernel

private theorem no_extra (k q : ℕ) (lo : 205208119≤q) (hi : q<206990967) (hL : low q)
    (hH : ∃ a ∈ (List.range 51).sublistsLen k, ∃ b ∈ (List.range' 51 17).sublistsLen k,
      q = 156659319 + (a.map (fun i => v 50-v i)).sum + (b.map (fun i => v i-v 50)).sum)
    (safe : (outputs k (clipped ups k 0 50331648)).all (fun q => !lowHit q)=true) :
    q∈positives := by
  have point := (low_mem 205208119 206990967 q (by decide)).mpr ⟨⟨lo,hi⟩,hL⟩
  rw [lowEq] at point
  have recorded := List.all_eq_true.mp classifiesLow q point
  have seen := in_outputs k q lo hi hH
  have misses := List.all_eq_true.mp safe q seen
  cases bit : lowHit q with
  | false =>
    apply List.contains_iff_mem.mp
    simpa only [bit,Bool.or_false] using recorded
  | true => simp [bit] at misses


private def u2part0 : List ℕ := [48990467,47978079,45894270,46011088,43927279,42914891,47647548,39707658,37623849,36611461,34644470,47391307,43665036,35725146,33641337,32628949,30661958]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean2part0 : (outputs 2 u2part0).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u2part1 : List ℕ := [24358528,46643772,42917501,34977611,32893802,31881414]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean2part1 : (outputs 2 u2part1).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u2part2 : List ℕ := [29914423,23610993,19628481,45195855,41469584]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean2part2 : (outputs 2 u2part2).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u2part3 : List ℕ := [33529694,31445885,30433497,28466506]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean2part3 : (outputs 2 u2part3).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u2part4 : List ℕ := [22163076,18180564]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean2part4 : (outputs 2 u2part4).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u2part5 : List ℕ := [17433029,49806899,43138526,39412255,31472365,29388556]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean2part5 : (outputs 2 u2part5).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u2part6 : List ℕ := [28376168,26409177,20105747]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean2part6 : (outputs 2 u2part6).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u2part7 : List ℕ := [16123235,15375700]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean2part7 : (outputs 2 u2part7).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u2part8 : List ℕ := [13927783,49150790,42482417,38756146,30816256,28732447]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean2part8 : (outputs 2 u2part8).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u2part9 : List ℕ := [27720059,25753068,19449638]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean2part9 : (outputs 2 u2part9).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u2part10 : List ℕ := [15467126,14719591]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean2part10 : (outputs 2 u2part10).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u2part11 : List ℕ := [13271674,11214345,48673259,47268441,40600068,36873797]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean2part11 : (outputs 2 u2part11).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u2part12 : List ℕ := [28933907,26850098,25837710]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean2part12 : (outputs 2 u2part12).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u2part13 : List ℕ := [23870719,17567289]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean2part13 : (outputs 2 u2part13).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u2part14 : List ℕ := [13584777,12837242]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean2part14 : (outputs 2 u2part14).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u2part15 : List ℕ := [11389325,9331996]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean2part15 : (outputs 2 u2part15).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u2part16 : List ℕ := [8675887,49798422,46915425,45510607,38842234,35115963,27176073]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean2part16 : (outputs 2 u2part16).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u2part17 : List ℕ := [25092264,24079876,22112885]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean2part17 : (outputs 2 u2part17).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u2part18 : List ℕ := [15809455,11826943]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean2part18 : (outputs 2 u2part18).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u2part19 : List ℕ := [11079408,9631491]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean2part19 : (outputs 2 u2part19).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u2part20 : List ℕ := [7574162,6918053]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean2part20 : (outputs 2 u2part20).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u2part21 : List ℕ := [5035704]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean2part21 : (outputs 2 u2part21).all (fun q => !lowHit q)=true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def upperEq2 : clipped ups 2 0 50331648 = u2part0 ++ (u2part1 ++ (u2part2 ++ (u2part3 ++ (u2part4 ++ (u2part5 ++ (u2part6 ++ (u2part7 ++ (u2part8 ++ (u2part9 ++ (u2part10 ++ (u2part11 ++ (u2part12 ++ (u2part13 ++ (u2part14 ++ (u2part15 ++ (u2part16 ++ (u2part17 ++ (u2part18 ++ (u2part19 ++ (u2part20 ++ (u2part21))))))))))))))))))))) := by
  decide +kernel

private theorem finalSafe2 : (outputs 2 (clipped ups 2 0 50331648)).all
    (fun q => !lowHit q)=true := by
  rw [upperEq2]
  simp only [outputs_append,List.all_append,clean2part0, clean2part1, clean2part2, clean2part3, clean2part4, clean2part5, clean2part6, clean2part7, clean2part8, clean2part9, clean2part10, clean2part11, clean2part12, clean2part13, clean2part14, clean2part15, clean2part16, clean2part17, clean2part18, clean2part19, clean2part20, clean2part21,Bool.and_self]

set_option maxRecDepth 10000 in
private theorem result : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro q lo hi low k lower upper high
  have rank : k=2 := by omega
  subst k
  exact no_extra 2 q lo hi low high finalSafe2

end Sparse148Arithmetic

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 := Sparse148Arithmetic.result
