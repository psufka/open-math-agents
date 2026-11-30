import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
    (clipped downs k (202762739-(156659319+u)) (205208119-(156659319+u))).map (fun d => 156659319+d+u))

private theorem in_outputs (k q : ℕ) (lo : 202762739≤q) (hi : q<205208119)
    (h : ∃ a ∈ (List.range 51).sublistsLen k, ∃ b ∈ (List.range' 51 17).sublistsLen k,
      q = 156659319 + (a.map (fun i => v 50-v i)).sum + (b.map (fun i => v i-v 50)).sum) :
    q∈outputs k (clipped ups k 0 48548800) := by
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

private def lowHit (q : ℕ) : Bool := (if q < 204017799 then (if q < 203466077 then (if q < 203094955 then (if q < 202937711 then (if q < 202881673 then (if q < 202824864 then (if q < 202794481 then (if q < 202769896 then (if q < 202768724 then (q == 202763036) else (q == 202768724)) else (if q < 202788217 then (q == 202769896) else (if q < 202790242 then (q == 202788217) else (q == 202790242)))) else (if q < 202810216 then (if q < 202800203 then (q == 202794481) else (if q < 202801750 then (q == 202800203) else (q == 202801750))) else (if q < 202811503 then (q == 202810216) else (if q < 202812690 then (q == 202811503) else (q == 202812690))))) else (if q < 202859531 then (if q < 202831234 then (if q < 202826719 then (q == 202824864) else (q == 202826719)) else (if q < 202832236 then (q == 202831234) else (if q < 202848141 then (q == 202832236) else (q == 202848141)))) else (if q < 202875512 then (if q < 202863278 then (q == 202859531) else (if q < 202867205 then (q == 202863278) else (q == 202867205))) else (if q < 202876130 then (q == 202875512) else (if q < 202877875 then (q == 202876130) else (q == 202877875)))))) else (if q < 202923441 then (if q < 202889577 then (if q < 202887017 then (if q < 202882425 then (q == 202881673) else (q == 202882425)) else (if q < 202887628 then (q == 202887017) else (if q < 202889146 then (q == 202887628) else (q == 202889146)))) else (if q < 202907649 then (if q < 202891152 then (q == 202889577) else (if q < 202903149 then (q == 202891152) else (q == 202903149))) else (if q < 202911824 then (q == 202907649) else (if q < 202917662 then (q == 202911824) else (q == 202917662))))) else (if q < 202933982 then (if q < 202925474 then (if q < 202924954 then (q == 202923441) else (q == 202924954)) else (if q < 202933873 then (q == 202925474) else (if q < 202933924 then (q == 202933873) else (q == 202933924)))) else (if q < 202934406 then (if q < 202934165 then (q == 202933982) else (if q < 202934211 then (q == 202934165) else (q == 202934211))) else (if q < 202935029 then (q == 202934406) else (if q < 202936810 then (q == 202935029) else (q == 202936810))))))) else (if q < 202996569 then (if q < 202974935 then (if q < 202948108 then (if q < 202940652 then (if q < 202939534 then (q == 202937711) else (q == 202939534)) else (if q < 202941672 then (q == 202940652) else (if q < 202945637 then (q == 202941672) else (q == 202945637)))) else (if q < 202966740 then (if q < 202954195 then (q == 202948108) else (if q < 202964302 then (q == 202954195) else (q == 202964302))) else (if q < 202972362 then (q == 202966740) else (if q < 202974624 then (q == 202972362) else (q == 202974624))))) else (if q < 202984352 then (if q < 202982375 then (if q < 202981394 then (q == 202974935) else (q == 202981394)) else (if q < 202983751 then (q == 202982375) else (if q < 202983995 then (q == 202983751) else (q == 202983995)))) else (if q < 202994592 then (if q < 202990150 then (q == 202984352) else (if q < 202991554 then (q == 202990150) else (q == 202991554))) else (if q < 202995526 then (q == 202994592) else (if q < 202996536 then (q == 202995526) else (q == 202996536)))))) else (if q < 203017826 then (if q < 203006425 then (if q < 203000186 then (if q < 202998878 then (q == 202996569) else (q == 202998878)) else (if q < 203002157 then (q == 203000186) else (if q < 203005953 then (q == 203002157) else (q == 203005953)))) else (if q < 203011790 then (if q < 203007739 then (q == 203006425) else (if q < 203010352 then (q == 203007739) else (q == 203010352))) else (if q < 203016573 then (q == 203011790) else (if q < 203017752 then (q == 203016573) else (q == 203017752))))) else (if q < 203044151 then (if q < 203030866 then (if q < 203019270 then (q == 203017826) else (if q < 203030417 then (q == 203019270) else (q == 203030417))) else (if q < 203034255 then (q == 203030866) else (if q < 203039745 then (q == 203034255) else (q == 203039745)))) else (if q < 203067262 then (if q < 203052189 then (q == 203044151) else (if q < 203066378 then (q == 203052189) else (q == 203066378))) else (if q < 203083983 then (q == 203067262) else (if q < 203084942 then (q == 203083983) else (q == 203084942)))))))) else (if q < 203231487 then (if q < 203153672 then (if q < 203137739 then (if q < 203111458 then (if q < 203106508 then (if q < 203096155 then (q == 203094955) else (q == 203096155)) else (if q < 203108819 then (q == 203106508) else (if q < 203110211 then (q == 203108819) else (q == 203110211)))) else (if q < 203131606 then (if q < 203119360 then (q == 203111458) else (if q < 203126936 then (q == 203119360) else (q == 203126936))) else (if q < 203135356 then (q == 203131606) else (if q < 203136949 then (q == 203135356) else (q == 203136949))))) else (if q < 203145982 then (if q < 203143880 then (if q < 203143399 then (q == 203137739) else (q == 203143399)) else (if q < 203145873 then (q == 203143880) else (if q < 203145924 then (q == 203145873) else (q == 203145924)))) else (if q < 203149711 then (if q < 203146211 then (q == 203145982) else (if q < 203147029 then (q == 203146211) else (q == 203147029))) else (if q < 203149813 then (q == 203149711) else (if q < 203153452 then (q == 203149813) else (q == 203153452)))))) else (if q < 203188617 then (if q < 203166195 then (if q < 203157637 then (if q < 203154233 then (q == 203153672) else (q == 203154233)) else (if q < 203159050 then (q == 203157637) else (if q < 203160108 then (q == 203159050) else (q == 203160108)))) else (if q < 203178503 then (if q < 203173369 then (q == 203166195) else (if q < 203175470 then (q == 203173369) else (q == 203175470))) else (if q < 203178740 then (q == 203178503) else (if q < 203184864 then (q == 203178740) else (q == 203184864))))) else (if q < 203203554 then (if q < 203195403 then (if q < 203195289 then (q == 203188617) else (q == 203195289)) else (if q < 203196352 then (q == 203195403) else (if q < 203196563 then (q == 203196352) else (q == 203196563)))) else (if q < 203226320 then (if q < 203207518 then (q == 203203554) else (if q < 203218141 then (q == 203207518) else (q == 203218141))) else (if q < 203228154 then (q == 203226320) else (if q < 203229826 then (q == 203228154) else (q == 203229826))))))) else (if q < 203334763 then (if q < 203266802 then (if q < 203247156 then (if q < 203242411 then (if q < 203238557 then (q == 203231487) else (q == 203238557)) else (if q < 203244657 then (q == 203242411) else (if q < 203247075 then (q == 203244657) else (q == 203247075)))) else (if q < 203260164 then (if q < 203251083 then (q == 203247156) else (if q < 203251745 then (q == 203251083) else (q == 203251745))) else (if q < 203264189 then (q == 203260164) else (if q < 203265017 then (q == 203264189) else (q == 203265017))))) else (if q < 203298944 then (if q < 203285874 then (if q < 203277511 then (q == 203266802) else (q == 203277511)) else (if q < 203295045 then (q == 203285874) else (if q < 203296127 then (q == 203295045) else (q == 203296127)))) else (if q < 203308155 then (if q < 203302314 then (q == 203298944) else (if q < 203302735 then (q == 203302314) else (q == 203302735))) else (if q < 203328013 then (q == 203308155) else (if q < 203329762 then (q == 203328013) else (q == 203329762)))))) else (if q < 203402825 then (if q < 203365261 then (if q < 203338690 then (if q < 203336320 then (q == 203334763) else (q == 203336320)) else (if q < 203343606 then (q == 203338690) else (if q < 203343671 then (q == 203343606) else (q == 203343671)))) else (if q < 203379081 then (if q < 203367448 then (q == 203365261) else (if q < 203378470 then (q == 203367448) else (q == 203378470))) else (if q < 203381524 then (q == 203379081) else (if q < 203383023 then (q == 203381524) else (q == 203383023))))) else (if q < 203420668 then (if q < 203409930 then (if q < 203406280 then (q == 203402825) else (if q < 203407289 then (q == 203406280) else (q == 203407289))) else (if q < 203413959 then (q == 203409930) else (if q < 203414439 then (q == 203413959) else (q == 203414439)))) else (if q < 203449332 then (if q < 203425173 then (q == 203420668) else (if q < 203443223 then (q == 203425173) else (q == 203443223))) else (if q < 203462570 then (q == 203449332) else (if q < 203463473 then (q == 203462570) else (q == 203463473))))))))) else (if q < 203758631 then (if q < 203641273 then (if q < 203570189 then (if q < 203553829 then (if q < 203503905 then (if q < 203471160 then (if q < 203466388 then (q == 203466077) else (q == 203466388)) else (if q < 203472888 then (q == 203471160) else (if q < 203480028 then (q == 203472888) else (q == 203480028)))) else (if q < 203528070 then (if q < 203514735 then (q == 203503905) else (if q < 203524794 then (q == 203514735) else (q == 203524794))) else (if q < 203529331 then (q == 203528070) else (if q < 203539928 then (q == 203529331) else (q == 203539928))))) else (if q < 203558763 then (if q < 203558425 then (if q < 203554880 then (q == 203553829) else (q == 203554880)) else (if q < 203558476 then (q == 203558425) else (if q < 203558534 then (q == 203558476) else (q == 203558534)))) else (if q < 203561362 then (if q < 203558958 then (q == 203558763) else (if q < 203559581 then (q == 203558958) else (q == 203559581))) else (if q < 203562263 then (q == 203561362) else (if q < 203566224 then (q == 203562263) else (q == 203566224)))))) else (if q < 203608904 then (if q < 203583314 then (if q < 203578747 then (if q < 203572660 then (q == 203570189) else (q == 203572660)) else (if q < 203579448 then (q == 203578747) else (if q < 203583011 then (q == 203579448) else (q == 203583011)))) else (if q < 203595139 then (if q < 203585393 then (q == 203583314) else (if q < 203591292 then (q == 203585393) else (q == 203591292))) else (if q < 203597123 then (q == 203595139) else (if q < 203604621 then (q == 203597123) else (q == 203604621))))) else (if q < 203622584 then (if q < 203614825 then (if q < 203613227 then (q == 203608904) else (q == 203613227)) else (if q < 203616106 then (q == 203614825) else (if q < 203621098 then (q == 203616106) else (q == 203621098)))) else (if q < 203632726 then (if q < 203622713 then (q == 203622584) else (if q < 203623116 then (q == 203622713) else (q == 203623116))) else (if q < 203632930 then (q == 203632726) else (if q < 203635375 then (q == 203632930) else (q == 203635375))))))) else (if q < 203723997 then (if q < 203683075 then (if q < 203651239 then (if q < 203642378 then (if q < 203642161 then (q == 203641273) else (q == 203642161)) else (if q < 203649229 then (q == 203642378) else (if q < 203650503 then (q == 203649229) else (q == 203650503)))) else (if q < 203673009 then (if q < 203664297 then (q == 203651239) else (if q < 203669847 then (q == 203664297) else (q == 203669847))) else (if q < 203676741 then (q == 203673009) else (if q < 203676927 then (q == 203676741) else (q == 203676927))))) else (if q < 203711891 then (if q < 203705799 then (if q < 203692028 then (q == 203683075) else (q == 203692028)) else (if q < 203705938 then (q == 203705799) else (if q < 203709449 then (q == 203705938) else (q == 203709449)))) else (if q < 203723710 then (if q < 203720707 then (q == 203711891) else (if q < 203723659 then (q == 203720707) else (q == 203723659))) else (if q < 203723737 then (q == 203723710) else (if q < 203723768 then (q == 203723737) else (q == 203723768)))))) else (if q < 203735423 then (if q < 203729751 then (if q < 203724815 then (if q < 203724192 then (q == 203723997) else (q == 203724192)) else (if q < 203726596 then (q == 203724815) else (if q < 203727497 then (q == 203726596) else (q == 203727497)))) else (if q < 203731458 then (if q < 203730200 then (q == 203729751) else (if q < 203731286 then (q == 203730200) else (q == 203731286))) else (if q < 203734022 then (q == 203731458) else (if q < 203734334 then (q == 203734022) else (q == 203734334))))) else (if q < 203755803 then (if q < 203743981 then (if q < 203737685 then (q == 203735423) else (if q < 203737894 then (q == 203737685) else (q == 203737894))) else (if q < 203755694 then (q == 203743981) else (if q < 203755745 then (q == 203755694) else (q == 203755745)))) else (if q < 203756227 then (if q < 203756032 then (q == 203755803) else (if q < 203756158 then (q == 203756032) else (q == 203756158))) else (if q < 203756526 then (q == 203756227) else (if q < 203756850 then (q == 203756526) else (q == 203756850)))))))) else (if q < 203917976 then (if q < 203807951 then (if q < 203776016 then (if q < 203766320 then (if q < 203761179 then (if q < 203759532 then (q == 203758631) else (q == 203759532)) else (if q < 203763493 then (q == 203761179) else (if q < 203765860 then (q == 203763493) else (q == 203765860)))) else (if q < 203771225 then (if q < 203767458 then (q == 203766320) else (if q < 203769929 then (q == 203767458) else (q == 203769929))) else (if q < 203774138 then (q == 203771225) else (if q < 203775873 then (q == 203774138) else (q == 203775873))))) else (if q < 203790816 then (if q < 203783547 then (if q < 203781340 then (q == 203776016) else (q == 203781340)) else (if q < 203786498 then (q == 203783547) else (if q < 203788561 then (q == 203786498) else (q == 203788561)))) else (if q < 203799498 then (if q < 203792376 then (q == 203790816) else (if q < 203796691 then (q == 203792376) else (q == 203796691))) else (if q < 203806173 then (q == 203799498) else (if q < 203807612 then (q == 203806173) else (q == 203807612)))))) else (if q < 203841975 then (if q < 203829531 then (if q < 203819841 then (if q < 203813375 then (q == 203807951) else (q == 203813375)) else (if q < 203824561 then (q == 203819841) else (if q < 203825227 then (q == 203824561) else (q == 203825227)))) else (if q < 203835124 then (if q < 203833027 then (q == 203829531) else (if q < 203833156 then (q == 203833027) else (q == 203833156))) else (if q < 203836954 then (q == 203835124) else (if q < 203839647 then (q == 203836954) else (q == 203839647))))) else (if q < 203874010 then (if q < 203849562 then (if q < 203842256 then (q == 203841975) else (q == 203842256)) else (if q < 203851512 then (q == 203849562) else (if q < 203861566 then (q == 203851512) else (q == 203861566)))) else (if q < 203901768 then (if q < 203877481 then (q == 203874010) else (if q < 203885941 then (q == 203877481) else (q == 203885941))) else (if q < 203903540 then (q == 203901768) else (if q < 203908816 then (q == 203903540) else (q == 203908816))))))) else (if q < 203967394 then (if q < 203953427 then (if q < 203927287 then (if q < 203923806 then (if q < 203921392 then (q == 203917976) else (q == 203921392)) else (if q < 203924417 then (q == 203923806) else (if q < 203924606 then (q == 203924417) else (q == 203924606)))) else (if q < 203945532 then (if q < 203928600 then (q == 203927287) else (if q < 203940785 then (q == 203928600) else (q == 203940785))) else (if q < 203949459 then (q == 203945532) else (if q < 203950758 then (q == 203949459) else (q == 203950758))))) else (if q < 203959933 then (if q < 203959595 then (if q < 203955053 then (q == 203953427) else (q == 203955053)) else (if q < 203959646 then (q == 203959595) else (if q < 203959704 then (q == 203959646) else (q == 203959704)))) else (if q < 203962532 then (if q < 203960128 then (q == 203959933) else (if q < 203960751 then (q == 203960128) else (q == 203960751))) else (if q < 203963433 then (q == 203962532) else (if q < 203964341 then (q == 203963433) else (q == 203964341)))))) else (if q < 204011413 then (if q < 203985075 then (if q < 203973830 then (if q < 203971359 then (q == 203967394) else (q == 203971359)) else (if q < 203979917 then (q == 203973830) else (if q < 203982072 then (q == 203979917) else (q == 203982072)))) else (if q < 204006591 then (if q < 203992000 then (q == 203985075) else (if q < 203992462 then (q == 203992000) else (q == 203992462))) else (if q < 204010074 then (q == 204006591) else (if q < 204011135 then (q == 204010074) else (q == 204011135))))) else (if q < 204012799 then (if q < 204011724 then (if q < 204011643 then (q == 204011413) else (if q < 204011694 then (q == 204011643) else (q == 204011694))) else (if q < 204011752 then (q == 204011724) else (if q < 204011981 then (q == 204011752) else (q == 204011981)))) else (if q < 204016604 then (if q < 204014580 then (q == 204012799) else (if q < 204015481 then (q == 204014580) else (q == 204015481))) else (if q < 204017110 then (q == 204016604) else (if q < 204017276 then (q == 204017110) else (q == 204017276)))))))))) else (if q < 204623072 then (if q < 204265013 then (if q < 204184608 then (if q < 204092521 then (if q < 204044510 then (if q < 204027377 then (if q < 204019932 then (if q < 204019442 then (q == 204017799) else (q == 204019442)) else (if q < 204023407 then (q == 204019932) else (if q < 204025878 then (q == 204023407) else (q == 204025878)))) else (if q < 204033107 then (if q < 204031913 then (q == 204027377) else (if q < 204031965 then (q == 204031913) else (q == 204031965))) else (if q < 204037553 then (q == 204033107) else (if q < 204038790 then (q == 204037553) else (q == 204038790))))) else (if q < 204060667 then (if q < 204055444 then (if q < 204048141 then (q == 204044510) else (q == 204048141)) else (if q < 204055947 then (q == 204055444) else (if q < 204060497 then (q == 204055947) else (q == 204060497)))) else (if q < 204069324 then (if q < 204062122 then (q == 204060667) else (if q < 204065467 then (q == 204062122) else (q == 204065467))) else (if q < 204076846 then (q == 204069324) else (if q < 204090944 then (q == 204076846) else (q == 204090944)))))) else (if q < 204121877 then (if q < 204104211 then (if q < 204095596 then (if q < 204094198 then (q == 204092521) else (q == 204094198)) else (if q < 204098899 then (q == 204095596) else (if q < 204099332 then (q == 204098899) else (q == 204099332)))) else (if q < 204118212 then (if q < 204104580 then (q == 204104211) else (if q < 204117515 then (q == 204104580) else (q == 204117515))) else (if q < 204118823 then (q == 204118212) else (if q < 204120714 then (q == 204118823) else (q == 204120714))))) else (if q < 204157328 then (if q < 204129959 then (if q < 204124556 then (q == 204121877) else (q == 204124556)) else (if q < 204146574 then (q == 204129959) else (if q < 204157234 then (q == 204146574) else (q == 204157234)))) else (if q < 204167569 then (if q < 204160946 then (q == 204157328) else (if q < 204166311 then (q == 204160946) else (q == 204166311))) else (if q < 204173925 then (q == 204167569) else (if q < 204180319 then (q == 204173925) else (q == 204180319))))))) else (if q < 204214534 then (if q < 204195839 then (if q < 204189835 then (if q < 204189497 then (if q < 204189269 then (q == 204184608) else (q == 204189269)) else (if q < 204189548 then (q == 204189497) else (if q < 204189606 then (q == 204189548) else (q == 204189606)))) else (if q < 204192434 then (if q < 204190030 then (q == 204189835) else (if q < 204190653 then (q == 204190030) else (q == 204190653))) else (if q < 204192611 then (q == 204192434) else (if q < 204193335 then (q == 204192611) else (q == 204193335))))) else (if q < 204203732 then (if q < 204197296 then (if q < 204197252 then (q == 204195839) else (q == 204197252)) else (if q < 204200902 then (q == 204197296) else (if q < 204201261 then (q == 204200902) else (q == 204201261)))) else (if q < 204207621 then (if q < 204205819 then (q == 204203732) else (if q < 204206130 then (q == 204205819) else (q == 204206130))) else (if q < 204209376 then (q == 204207621) else (if q < 204209819 then (q == 204209376) else (q == 204209819)))))) else (if q < 204222908 then (if q < 204215690 then (if q < 204214643 then (if q < 204214585 then (q == 204214534) else (q == 204214585)) else (if q < 204214872 then (q == 204214643) else (if q < 204215067 then (q == 204214872) else (q == 204215067)))) else (if q < 204221011 then (if q < 204217471 then (q == 204215690) else (if q < 204218372 then (q == 204217471) else (q == 204218372))) else (if q < 204222333 then (q == 204221011) else (if q < 204222364 then (q == 204222333) else (q == 204222364))))) else (if q < 204234856 then (if q < 204226298 then (if q < 204223924 then (q == 204222908) else (if q < 204224646 then (q == 204223924) else (q == 204224646))) else (if q < 204228769 then (q == 204226298) else (if q < 204229799 then (q == 204228769) else (q == 204229799)))) else (if q < 204247178 then (if q < 204237779 then (q == 204234856) else (if q < 204239976 then (q == 204237779) else (q == 204239976))) else (if q < 204247401 then (q == 204247178) else (if q < 204263340 then (q == 204247401) else (q == 204263340)))))))) else (if q < 204445218 then (if q < 204343843 then (if q < 204301849 then (if q < 204285193 then (if q < 204273059 then (if q < 204272215 then (q == 204265013) else (q == 204272215)) else (if q < 204273450 then (q == 204273059) else (if q < 204273489 then (q == 204273450) else (q == 204273489)))) else (if q < 204295970 then (if q < 204293964 then (q == 204285193) else (if q < 204295369 then (q == 204293964) else (q == 204295369))) else (if q < 204297762 then (q == 204295970) else (if q < 204298487 then (q == 204297762) else (q == 204298487))))) else (if q < 204320406 then (if q < 204310897 then (if q < 204307813 then (q == 204301849) else (q == 204307813)) else (if q < 204311808 then (q == 204310897) else (if q < 204314824 then (q == 204311808) else (q == 204314824)))) else (if q < 204330546 then (if q < 204325726 then (q == 204320406) else (if q < 204328457 then (q == 204325726) else (q == 204328457))) else (if q < 204331834 then (q == 204330546) else (if q < 204332850 then (q == 204331834) else (q == 204332850)))))) else (if q < 204393170 then (if q < 204376816 then (if q < 204360502 then (if q < 204351779 then (q == 204343843) else (q == 204351779)) else (if q < 204369495 then (q == 204360502) else (if q < 204372946 then (q == 204369495) else (q == 204372946)))) else (if q < 204387230 then (if q < 204380460 then (q == 204376816) else (if q < 204380505 then (q == 204380460) else (q == 204380505))) else (if q < 204388569 then (q == 204387230) else (if q < 204390245 then (q == 204388569) else (q == 204390245))))) else (if q < 204412267 then (if q < 204403013 then (if q < 204401677 then (q == 204393170) else (q == 204401677)) else (if q < 204408575 then (q == 204403013) else (if q < 204410267 then (q == 204408575) else (q == 204410267)))) else (if q < 204428547 then (if q < 204414546 then (q == 204412267) else (if q < 204417156 then (q == 204414546) else (q == 204417156))) else (if q < 204435048 then (q == 204428547) else (if q < 204442211 then (q == 204435048) else (q == 204442211))))))) else (if q < 204511653 then (if q < 204463982 then (if q < 204454310 then (if q < 204453972 then (if q < 204450913 then (q == 204445218) else (q == 204450913)) else (if q < 204454023 then (q == 204453972) else (if q < 204454081 then (q == 204454023) else (q == 204454081)))) else (if q < 204456274 then (if q < 204454505 then (q == 204454310) else (if q < 204455128 then (q == 204454505) else (q == 204455128))) else (if q < 204456909 then (q == 204456274) else (if q < 204457810 then (q == 204456909) else (q == 204457810))))) else (if q < 204480595 then (if q < 204468207 then (if q < 204465736 then (q == 204463982) else (q == 204465736)) else (if q < 204474294 then (q == 204468207) else (if q < 204475950 then (q == 204474294) else (q == 204475950)))) else (if q < 204489284 then (if q < 204486121 then (q == 204480595) else (if q < 204486839 then (q == 204486121) else (q == 204486839))) else (if q < 204504451 then (q == 204489284) else (if q < 204505750 then (q == 204504451) else (q == 204505750)))))) else (if q < 204575899 then (if q < 204557798 then (if q < 204537925 then (if q < 204526240 then (q == 204511653) else (q == 204526240)) else (if q < 204547744 then (q == 204537925) else (if q < 204554874 then (q == 204547744) else (q == 204554874)))) else (if q < 204569337 then (if q < 204558359 then (q == 204557798) else (if q < 204559844 then (q == 204558359) else (q == 204559844))) else (if q < 204572288 then (q == 204569337) else (if q < 204574866 then (q == 204572288) else (q == 204574866))))) else (if q < 204613677 then (if q < 204592462 then (if q < 204579694 then (q == 204575899) else (if q < 204583396 then (q == 204579694) else (q == 204583396))) else (if q < 204602475 then (q == 204592462) else (if q < 204609511 then (q == 204602475) else (q == 204609511)))) else (if q < 204617994 then (if q < 204616254 then (q == 204613677) else (if q < 204617365 then (q == 204616254) else (q == 204617365))) else (if q < 204618978 then (q == 204617994) else (if q < 204622182 then (q == 204618978) else (q == 204622182))))))))) else (if q < 204832140 then (if q < 204741074 then (if q < 204715388 then (if q < 204692210 then (if q < 204648109 then (if q < 204638181 then (if q < 204635504 then (q == 204623072) else (q == 204635504)) else (if q < 204638949 then (q == 204638181) else (if q < 204642351 then (q == 204638949) else (q == 204642351)))) else (if q < 204680527 then (if q < 204651705 then (q == 204648109) else (if q < 204658449 then (q == 204651705) else (q == 204658449))) else (if q < 204683486 then (q == 204680527) else (if q < 204690997 then (q == 204683486) else (q == 204690997))))) else (if q < 204712776 then (if q < 204704083 then (if q < 204701284 then (q == 204692210) else (q == 204701284)) else (if q < 204704967 then (q == 204704083) else (if q < 204712725 then (q == 204704967) else (q == 204712725)))) else (if q < 204713258 then (if q < 204712834 then (q == 204712776) else (if q < 204713063 then (q == 204712834) else (q == 204713063))) else (if q < 204713881 then (q == 204713258) else (if q < 204714980 then (q == 204713881) else (q == 204714980)))))) else (if q < 204726801 then (if q < 204724489 then (if q < 204716563 then (if q < 204715662 then (q == 204715388) else (q == 204715662)) else (if q < 204720524 then (q == 204716563) else (if q < 204720641 then (q == 204720524) else (q == 204720641)))) else (if q < 204726319 then (if q < 204724568 then (q == 204724489) else (if q < 204726268 then (q == 204724568) else (q == 204726268))) else (if q < 204726377 then (q == 204726319) else (if q < 204726606 then (q == 204726377) else (q == 204726606))))) else (if q < 204731483 then (if q < 204727424 then (if q < 204726960 then (q == 204726801) else (q == 204726960)) else (if q < 204729205 then (q == 204727424) else (if q < 204730106 then (q == 204729205) else (q == 204730106)))) else (if q < 204735652 then (if q < 204733047 then (q == 204731483) else (if q < 204734067 then (q == 204733047) else (q == 204734067))) else (if q < 204738032 then (q == 204735652) else (if q < 204740503 then (q == 204738032) else (q == 204740503))))))) else (if q < 204776747 then (if q < 204770406 then (if q < 204757861 then (if q < 204745592 then (if q < 204742588 then (q == 204741074) else (q == 204742588)) else (if q < 204746238 then (q == 204745592) else (if q < 204746590 then (q == 204746238) else (q == 204746590)))) else (if q < 204763204 then (if q < 204759135 then (q == 204757861) else (if q < 204760689 then (q == 204759135) else (q == 204760689))) else (if q < 204764022 then (q == 204763204) else (if q < 204767866 then (q == 204764022) else (q == 204767866))))) else (if q < 204771169 then (if q < 204770831 then (if q < 204770570 then (q == 204770406) else (q == 204770570)) else (if q < 204770882 then (q == 204770831) else (if q < 204770940 then (q == 204770882) else (q == 204770940)))) else (if q < 204773768 then (if q < 204771364 then (q == 204771169) else (if q < 204771987 then (q == 204771364) else (q == 204771987))) else (if q < 204774669 then (q == 204773768) else (if q < 204775632 then (q == 204774669) else (q == 204775632)))))) else (if q < 204798225 then (if q < 204783949 then (if q < 204777646 then (if q < 204777208 then (q == 204776747) else (q == 204777208)) else (if q < 204778630 then (q == 204777646) else (if q < 204782595 then (q == 204778630) else (q == 204782595)))) else (if q < 204791153 then (if q < 204785066 then (q == 204783949) else (if q < 204785498 then (q == 204785066) else (q == 204785498))) else (if q < 204796678 then (q == 204791153) else (if q < 204796988 then (q == 204796678) else (q == 204796988))))) else (if q < 204816588 then (if q < 204807585 then (if q < 204802683 then (q == 204798225) else (if q < 204803698 then (q == 204802683) else (q == 204803698))) else (if q < 204810221 then (q == 204807585) else (if q < 204813627 then (q == 204810221) else (q == 204813627)))) else (if q < 204822834 then (if q < 204818597 then (q == 204816588) else (if q < 204821310 then (q == 204818597) else (q == 204821310))) else (if q < 204828512 then (q == 204822834) else (if q < 204831041 then (q == 204828512) else (q == 204831041)))))))) else (if q < 205070865 then (if q < 204939754 then (if q < 204889147 then (if q < 204858334 then (if q < 204844584 then (if q < 204839620 then (q == 204832140) else (q == 204839620)) else (if q < 204851955 then (q == 204844584) else (if q < 204854784 then (q == 204851955) else (q == 204854784)))) else (if q < 204876703 then (if q < 204868851 then (q == 204858334) else (if q < 204875007 then (q == 204868851) else (q == 204875007))) else (if q < 204887547 then (q == 204876703) else (if q < 204888550 then (q == 204887547) else (q == 204888550))))) else (if q < 204922924 then (if q < 204897952 then (if q < 204893888 then (q == 204889147) else (q == 204893888)) else (if q < 204910458 then (q == 204897952) else (if q < 204916884 then (q == 204910458) else (q == 204916884)))) else (if q < 204933113 then (if q < 204924001 then (q == 204922924) else (if q < 204929028 then (q == 204924001) else (q == 204929028))) else (if q < 204936994 then (q == 204933113) else (if q < 204939002 then (q == 204936994) else (q == 204939002)))))) else (if q < 205024087 then (if q < 204982767 then (if q < 204950732 then (if q < 204940644 then (q == 204939754) else (q == 204940644)) else (if q < 204968564 then (q == 204950732) else (if q < 204974141 then (q == 204968564) else (q == 204974141)))) else (if q < 204997857 then (if q < 204987684 then (q == 204982767) else (if q < 204988132 then (q == 204987684) else (q == 204988132))) else (if q < 205000245 then (q == 204997857) else (if q < 205020160 then (q == 205000245) else (q == 205020160))))) else (if q < 205042121 then (if q < 205026619 then (if q < 205026229 then (q == 205024087) else (q == 205026229)) else (if q < 205032247 then (q == 205026619) else (if q < 205032924 then (q == 205032247) else (q == 205032924)))) else (if q < 205070332 then (if q < 205051178 then (q == 205042121) else (if q < 205069015 then (q == 205051178) else (q == 205069015))) else (if q < 205070441 then (q == 205070332) else (if q < 205070670 then (q == 205070441) else (q == 205070670))))))) else (if q < 205142513 then (if q < 205090654 then (if q < 205080378 then (if q < 205073269 then (if q < 205071488 then (q == 205070865) else (q == 205071488)) else (if q < 205074170 then (q == 205073269) else (if q < 205080345 then (q == 205074170) else (q == 205080345)))) else (if q < 205084567 then (if q < 205081587 then (q == 205080378) else (if q < 205082096 then (q == 205081587) else (q == 205082096))) else (if q < 205085161 then (q == 205084567) else (if q < 205089762 then (q == 205085161) else (q == 205089762))))) else (if q < 205113836 then (if q < 205095569 then (if q < 205095130 then (q == 205090654) else (q == 205095130)) else (if q < 205096848 then (q == 205095569) else (if q < 205100053 then (q == 205096848) else (q == 205100053)))) else (if q < 205133326 then (if q < 205120811 then (q == 205113836) else (if q < 205128013 then (q == 205120811) else (q == 205128013))) else (if q < 205136104 then (q == 205133326) else (if q < 205139693 then (q == 205136104) else (q == 205139693)))))) else (if q < 205185376 then (if q < 205159843 then (if q < 205151474 then (if q < 205146300 then (q == 205142513) else (q == 205146300)) else (if q < 205154285 then (q == 205151474) else (if q < 205159014 then (q == 205154285) else (q == 205159014)))) else (if q < 205176204 then (if q < 205164691 then (q == 205159843) else (if q < 205165656 then (q == 205164691) else (q == 205165656))) else (if q < 205181677 then (q == 205176204) else (if q < 205181953 then (q == 205181677) else (q == 205181953))))) else (if q < 205193311 then (if q < 205188648 then (if q < 205186587 then (q == 205185376) else (if q < 205186668 then (q == 205186587) else (q == 205186668))) else (if q < 205191463 then (q == 205188648) else (if q < 205192074 then (q == 205191463) else (q == 205192074)))) else (if q < 205199548 then (if q < 205194426 then (q == 205193311) else (if q < 205195220 then (q == 205194426) else (q == 205195220))) else (if q < 205204406 then (q == 205199548) else (if q < 205207361 then (q == 205204406) else (q == 205207361)))))))))))
private def positives : List ℕ := [202763625,202969239,203044152,203146406,203148810,203181168,203522022,203532063,203982150,204012176,204043548,204077911,204269814,204461771,204509677,204599792,204629085,204987547,204987548,205000127,205043521,205070383,205078131,205103199]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def lowFrozen : List ℕ := eval% lowValues 202762739 205208119
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def lowEq : lowValues 202762739 205208119=lowFrozen := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def classifiesLow : lowFrozen.all (fun q => positives.contains q || lowHit q)=true := by
  decide +kernel

private theorem no_extra (k q : ℕ) (lo : 202762739≤q) (hi : q<205208119) (hL : low q)
    (hH : ∃ a ∈ (List.range 51).sublistsLen k, ∃ b ∈ (List.range' 51 17).sublistsLen k,
      q = 156659319 + (a.map (fun i => v 50-v i)).sum + (b.map (fun i => v i-v 50)).sum)
    (safe : (outputs k (clipped ups k 0 48548800)).all (fun q => !lowHit q)=true) :
    q∈positives := by
  have point := (low_mem 202762739 205208119 q (by decide)).mpr ⟨⟨lo,hi⟩,hL⟩
  rw [lowEq] at point
  have recorded := List.all_eq_true.mp classifiesLow q point
  have seen := in_outputs k q lo hi hH
  have misses := List.all_eq_true.mp safe q seen
  cases bit : lowHit q with
  | false =>
    apply List.contains_iff_mem.mp
    simpa only [bit,Bool.or_false] using recorded
  | true => simp [bit] at misses


private def u3part0 : List ℕ := [47811857,46799469,44832478,47064322,46051934,44084943,45165619,43081810,42069422,40102431,33799001,47700214,45616405,44604017,42637026,43717702,41633893,40621505,38654514,32351084,42970167,40886358,39873970,37906979,31603549]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part0 : (outputs 3 u3part0).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part1 : List ℕ := [27621037,45642885,43559076,42546688,40579697,41660373,39576564,38564176,36597185,30293755,40912838,38829029,37816641,35849650]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part1 : (outputs 3 u3part1).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part2 : List ℕ := [29546220,25563708,47404811,39464921,37381112,36368724,34401733]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part2 : (outputs 3 u3part2).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part3 : List ℕ := [28098303,24115791]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part3 : (outputs 3 u3part3).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part4 : List ℕ := [23368256,48194009,44986776,42902967,41890579,39923588,41004264,38920455,37908067,35941076]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part4 : (outputs 3 u3part4).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part5 : List ℕ := [29637646,48196619,40256729,38172920,37160532,35193541,28890111]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part5 : (outputs 3 u3part5).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part6 : List ℕ := [24907599,46748702,38808812,36725003,35712615,33745624]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part6 : (outputs 3 u3part6).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part7 : List ℕ := [27442194]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part7 : (outputs 3 u3part7).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part8 : List ℕ := [23459682]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part8 : (outputs 3 u3part8).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part9 : List ℕ := [22712147,48417644,44691373,36751483,34667674,33655286]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part9 : (outputs 3 u3part9).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part10 : List ℕ := [31688295,25384865]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part10 : (outputs 3 u3part10).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part11 : List ℕ := [21402353]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part11 : (outputs 3 u3part11).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part12 : List ℕ := [20654818]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part12 : (outputs 3 u3part12).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part13 : List ℕ := [19206901]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part13 : (outputs 3 u3part13).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part14 : List ℕ := [47324048,46311660,43104427,41020618,40008230,38041239,47061805,39121915,37038106,36025718,34058727,27755297,46314270,38374380,36290571,35278183,33311192]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part14 : (outputs 3 u3part14).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part15 : List ℕ := [27007762]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part15 : (outputs 3 u3part15).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part16 : List ℕ := [23025250,44866353,36926463,34842654,33830266]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part16 : (outputs 3 u3part16).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part17 : List ℕ := [31863275,25559845]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part17 : (outputs 3 u3part17).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part18 : List ℕ := [21577333]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part18 : (outputs 3 u3part18).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part19 : List ℕ := [20829798,46535295,42809024]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part19 : (outputs 3 u3part19).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part20 : List ℕ := [34869134,32785325,31772937,29805946]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part20 : (outputs 3 u3part20).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part21 : List ℕ := [23502516]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part21 : (outputs 3 u3part21).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part22 : List ℕ := [19520004]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part22 : (outputs 3 u3part22).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part23 : List ℕ := [18772469]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part23 : (outputs 3 u3part23).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part24 : List ℕ := [17324552]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part24 : (outputs 3 u3part24).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part25 : List ℕ := [45879186,42152915,34213025,32129216,31116828,29149837]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part25 : (outputs 3 u3part25).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part26 : List ℕ := [22846407]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part26 : (outputs 3 u3part26).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part27 : List ℕ := [18863895]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part27 : (outputs 3 u3part27).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part28 : List ℕ := [18116360]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part28 : (outputs 3 u3part28).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part29 : List ℕ := [16668443]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part29 : (outputs 3 u3part29).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part30 : List ℕ := [14611114]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part30 : (outputs 3 u3part30).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part31 : List ℕ := [47533205,47650023,45566214,44553826,41346593,39262784,38250396,36283405,45303971,37364081,35280272,34267884,32300893,25997463,48282707,44556436,36616546,34532737]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part31 : (outputs 3 u3part31).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part32 : List ℕ := [33520349,31553358,25249928]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part32 : (outputs 3 u3part32).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part33 : List ℕ := [21267416,46834790,43108519,35168629]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part33 : (outputs 3 u3part33).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part34 : List ℕ := [33084820,32072432,30105441]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part34 : (outputs 3 u3part34).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part35 : List ℕ := [23802011]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part35 : (outputs 3 u3part35).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part36 : List ℕ := [19819499]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part36 : (outputs 3 u3part36).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part37 : List ℕ := [19071964]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part37 : (outputs 3 u3part37).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part38 : List ℕ := [44777461,41051190,33111300,31027491,30015103]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part38 : (outputs 3 u3part38).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part39 : List ℕ := [28048112]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part39 : (outputs 3 u3part39).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part40 : List ℕ := [21744682]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part40 : (outputs 3 u3part40).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part41 : List ℕ := [17762170]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part41 : (outputs 3 u3part41).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part42 : List ℕ := [17014635]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part42 : (outputs 3 u3part42).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part43 : List ℕ := [15566718]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part43 : (outputs 3 u3part43).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part44 : List ℕ := [44121352,40395081,32455191,30371382,29358994]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part44 : (outputs 3 u3part44).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part45 : List ℕ := [27392003]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part45 : (outputs 3 u3part45).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part46 : List ℕ := [21088573]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part46 : (outputs 3 u3part46).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part47 : List ℕ := [17106061]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part47 : (outputs 3 u3part47).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part48 : List ℕ := [16358526]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part48 : (outputs 3 u3part48).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part49 : List ℕ := [14910609]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part49 : (outputs 3 u3part49).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part50 : List ℕ := [12853280]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part50 : (outputs 3 u3part50).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part51 : List ℕ := [42239003,38512732,30572842,28489033]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part51 : (outputs 3 u3part51).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part52 : List ℕ := [27476645,25509654]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part52 : (outputs 3 u3part52).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part53 : List ℕ := [19206224]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part53 : (outputs 3 u3part53).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part54 : List ℕ := [15223712]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part54 : (outputs 3 u3part54).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part55 : List ℕ := [14476177]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part55 : (outputs 3 u3part55).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part56 : List ℕ := [13028260]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part56 : (outputs 3 u3part56).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part57 : List ℕ := [10970931]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part57 : (outputs 3 u3part57).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u3part58 : List ℕ := [10314822]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean3part58 : (outputs 3 u3part58).all (fun q => !lowHit q)=true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def upperEq3 : clipped ups 3 0 48548800 = u3part0 ++ (u3part1 ++ (u3part2 ++ (u3part3 ++ (u3part4 ++ (u3part5 ++ (u3part6 ++ (u3part7 ++ (u3part8 ++ (u3part9 ++ (u3part10 ++ (u3part11 ++ (u3part12 ++ (u3part13 ++ (u3part14 ++ (u3part15 ++ (u3part16 ++ (u3part17 ++ (u3part18 ++ (u3part19 ++ (u3part20 ++ (u3part21 ++ (u3part22 ++ (u3part23 ++ (u3part24 ++ (u3part25 ++ (u3part26 ++ (u3part27 ++ (u3part28 ++ (u3part29 ++ (u3part30 ++ (u3part31 ++ (u3part32 ++ (u3part33 ++ (u3part34 ++ (u3part35 ++ (u3part36 ++ (u3part37 ++ (u3part38 ++ (u3part39 ++ (u3part40 ++ (u3part41 ++ (u3part42 ++ (u3part43 ++ (u3part44 ++ (u3part45 ++ (u3part46 ++ (u3part47 ++ (u3part48 ++ (u3part49 ++ (u3part50 ++ (u3part51 ++ (u3part52 ++ (u3part53 ++ (u3part54 ++ (u3part55 ++ (u3part56 ++ (u3part57 ++ (u3part58)))))))))))))))))))))))))))))))))))))))))))))))))))))))))) := by
  decide +kernel

private theorem finalSafe3 : (outputs 3 (clipped ups 3 0 48548800)).all
    (fun q => !lowHit q)=true := by
  rw [upperEq3]
  simp only [outputs_append,List.all_append,clean3part0, clean3part1, clean3part2, clean3part3, clean3part4, clean3part5, clean3part6, clean3part7, clean3part8, clean3part9, clean3part10, clean3part11, clean3part12, clean3part13, clean3part14, clean3part15, clean3part16, clean3part17, clean3part18, clean3part19, clean3part20, clean3part21, clean3part22, clean3part23, clean3part24, clean3part25, clean3part26, clean3part27, clean3part28, clean3part29, clean3part30, clean3part31, clean3part32, clean3part33, clean3part34, clean3part35, clean3part36, clean3part37, clean3part38, clean3part39, clean3part40, clean3part41, clean3part42, clean3part43, clean3part44, clean3part45, clean3part46, clean3part47, clean3part48, clean3part49, clean3part50, clean3part51, clean3part52, clean3part53, clean3part54, clean3part55, clean3part56, clean3part57, clean3part58,Bool.and_self]

set_option maxRecDepth 10000 in
private theorem result : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H3 := by
  intro q lo hi low k lower upper high
  have rank : k=3 := by omega
  subst k
  exact no_extra 3 q lo hi low high finalSafe3

end Sparse148Arithmetic

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H3 := Sparse148Arithmetic.result
