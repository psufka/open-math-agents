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


private def u4part0 : List ℕ := [48094987,41791557,48004649,46037658,39734228,47569120,46556732,44589741,38286311,46821585,45809197,43842206,37538776,33556264,48360928,47348540,45381549,39078119,47916144,46913011,45900623,43933632,37630202,48249285,46165476,45153088,43186097,36882667,32900155,47825806,45858815,46939491,44855682,43843294,41876303,35572873,46191956,44108147,43095759,41128768,34825338,30842826]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean4part0 : (outputs 4 u4part0).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u4part1 : List ℕ := [44744039,42660230,41647842,39680851,33377421,29394909,28647374,48229247,47481712,46478579,45466191,43499200,37195770,48000786,46033795,47114471,45030662,44018274,42051283]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean4part1 : (outputs 4 u4part1).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u4part2 : List ℕ := [35747853,46366936,44283127,43270739,41303748,35000318,31017806,46955845,45943457,43976466,45057142,42973333,41960945,39993954,33690524,44309607,42225798,41213410,39246419,32942989]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean4part2 : (outputs 4 u4part2).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u4part3 : List ℕ := [28960477,42861690,40777881,39765493,37798502,31495072]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean4part3 : (outputs 4 u4part3).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u4part4 : List ℕ := [27512560,26765025,48383545,46299736,45287348,43320357,44401033,42317224]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean4part4 : (outputs 4 u4part4).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u4part5 : List ℕ := [41304836,39337845,33034415,43653498,41569689,40557301,38590310,32286880,28304368,42205581,40121772,39109384,37142393]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean4part5 : (outputs 4 u4part5).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u4part6 : List ℕ := [30838963,26856451]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean4part6 : (outputs 4 u4part6).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u4part7 : List ℕ := [26108916,48088142,40148252,38064443,37052055,35085064]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean4part7 : (outputs 4 u4part7).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u4part8 : List ℕ := [28781634]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean4part8 : (outputs 4 u4part8).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u4part9 : List ℕ := [24799122]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean4part9 : (outputs 4 u4part9).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u4part10 : List ℕ := [24051587]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean4part10 : (outputs 4 u4part10).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u4part11 : List ℕ := [22603670]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean4part11 : (outputs 4 u4part11).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u4part12 : List ℕ := [48438404,46471413,47690869,45723878,46804554,44720745,43708357,41741366,35437936,47255340,46242952,44275961,45356637,43272828,42260440,40293449,33990019,44609102,42525293,41512905,39545914,33242484,29259972,47281820,45198011,44185623,42218632,43299308,41215499,40203111,38236120]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean4part12 : (outputs 4 u4part12).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u4part13 : List ℕ := [31932690,42551773,40467964,39455576,37488585,31185155]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean4part13 : (outputs 4 u4part13).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u4part14 : List ℕ := [27202643,41103856,39020047,38007659,36040668,29737238]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean4part14 : (outputs 4 u4part14).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u4part15 : List ℕ := [25754726]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean4part15 : (outputs 4 u4part15).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u4part16 : List ℕ := [25007191,46625711,44541902,43529514,41562523,42643199,40559390,39547002,37580011]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean4part16 : (outputs 4 u4part16).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u4part17 : List ℕ := [31276581,41895664,39811855,38799467,36832476,30529046]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean4part17 : (outputs 4 u4part17).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u4part18 : List ℕ := [26546534,48387637,40447747,38363938,37351550,35384559]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean4part18 : (outputs 4 u4part18).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u4part19 : List ℕ := [29081129]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean4part19 : (outputs 4 u4part19).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u4part20 : List ℕ := [25098617]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean4part20 : (outputs 4 u4part20).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u4part21 : List ℕ := [24351082,46330308,38390418,36306609,35294221,33327230]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean4part21 : (outputs 4 u4part21).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u4part22 : List ℕ := [27023800]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean4part22 : (outputs 4 u4part22).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u4part23 : List ℕ := [23041288]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean4part23 : (outputs 4 u4part23).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u4part24 : List ℕ := [22293753]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean4part24 : (outputs 4 u4part24).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u4part25 : List ℕ := [20845836]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean4part25 : (outputs 4 u4part25).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u4part26 : List ℕ := [47950595,44743362,42659553,41647165,39680174,40760850,38677041,37664653,35697662,29394232,47953205,40013315,37929506,36917118,34950127]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean4part26 : (outputs 4 u4part26).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u4part27 : List ℕ := [28646697]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean4part27 : (outputs 4 u4part27).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u4part28 : List ℕ := [24664185,46505288,38565398,36481589,35469201,33502210]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean4part28 : (outputs 4 u4part28).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u4part29 : List ℕ := [27198780]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean4part29 : (outputs 4 u4part29).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u4part30 : List ℕ := [23216268]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean4part30 : (outputs 4 u4part30).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u4part31 : List ℕ := [22468733]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean4part31 : (outputs 4 u4part31).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u4part32 : List ℕ := [48174230,44447959,36508069,34424260,33411872,31444881]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean4part32 : (outputs 4 u4part32).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u4part33 : List ℕ := [25141451]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean4part33 : (outputs 4 u4part33).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u4part34 : List ℕ := [21158939]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean4part34 : (outputs 4 u4part34).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u4part35 : List ℕ := [20411404]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean4part35 : (outputs 4 u4part35).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u4part36 : List ℕ := [18963487]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean4part36 : (outputs 4 u4part36).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u4part37 : List ℕ := [47518121,43791850,35851960,33768151,32755763,30788772]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean4part37 : (outputs 4 u4part37).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u4part38 : List ℕ := [24485342]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean4part38 : (outputs 4 u4part38).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u4part39 : List ℕ := [20502830]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean4part39 : (outputs 4 u4part39).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u4part40 : List ℕ := [19755295]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean4part40 : (outputs 4 u4part40).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u4part41 : List ℕ := [18307378]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean4part41 : (outputs 4 u4part41).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u4part42 : List ℕ := [16250049]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean4part42 : (outputs 4 u4part42).all (fun q => !lowHit q)=true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def upperEq4 : clipped ups 4 0 48548800 = u4part0 ++ (u4part1 ++ (u4part2 ++ (u4part3 ++ (u4part4 ++ (u4part5 ++ (u4part6 ++ (u4part7 ++ (u4part8 ++ (u4part9 ++ (u4part10 ++ (u4part11 ++ (u4part12 ++ (u4part13 ++ (u4part14 ++ (u4part15 ++ (u4part16 ++ (u4part17 ++ (u4part18 ++ (u4part19 ++ (u4part20 ++ (u4part21 ++ (u4part22 ++ (u4part23 ++ (u4part24 ++ (u4part25 ++ (u4part26 ++ (u4part27 ++ (u4part28 ++ (u4part29 ++ (u4part30 ++ (u4part31 ++ (u4part32 ++ (u4part33 ++ (u4part34 ++ (u4part35 ++ (u4part36 ++ (u4part37 ++ (u4part38 ++ (u4part39 ++ (u4part40 ++ (u4part41 ++ (u4part42)))))))))))))))))))))))))))))))))))))))))) := by
  decide +kernel

private theorem finalSafe4 : (outputs 4 (clipped ups 4 0 48548800)).all
    (fun q => !lowHit q)=true := by
  rw [upperEq4]
  simp only [outputs_append,List.all_append,clean4part0, clean4part1, clean4part2, clean4part3, clean4part4, clean4part5, clean4part6, clean4part7, clean4part8, clean4part9, clean4part10, clean4part11, clean4part12, clean4part13, clean4part14, clean4part15, clean4part16, clean4part17, clean4part18, clean4part19, clean4part20, clean4part21, clean4part22, clean4part23, clean4part24, clean4part25, clean4part26, clean4part27, clean4part28, clean4part29, clean4part30, clean4part31, clean4part32, clean4part33, clean4part34, clean4part35, clean4part36, clean4part37, clean4part38, clean4part39, clean4part40, clean4part41, clean4part42,Bool.and_self]


private def u5part0 : List ℕ := [47726784,47070675,45013346,43565429,42817894,38835382,45188326,43130997,47986510,41683080,47238975,40935545,36953033,42474888,47330401,41026971,46582866,40279436,36296924,48252451,47240063,45273072,38969642,47504916,46492528,44525537,38222107,34239595,48140808,46056999,45044611,43077620,36774190,32791678,32044143,43430492,47676593,41373163,48195667,46228676,39925246,48460520,47448132,45481141,39177711,35195199,47020484,40717054,47539558,45572567,39269137,47804411,46792023]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean5part0 : (outputs 5 u5part0).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u5part1 : List ℕ := [44825032,38521602,34539090,47497750,46494617,45482229,43515238,37211808,47830891,45747082,44734694,42767703,36464273,32481761,46382974,44299165,43286777,41319786,35016356,31033844]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean5part1 : (outputs 5 u5part1).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u5part2 : List ℕ := [30286309,48117514,47105126,45138135,38834705,47672730,46669597,45657209,43690218,37386788,48005871,45922062,44909674,42942683,36639253,32656741,47582392,45615401,46696077,44612268,43599880,41632889,35329459,45948542,43864733,42852345,40885354,34581924]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean5part2 : (outputs 5 u5part2).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u5part3 : List ℕ := [30599412,44500625,42416816,41404428,39437437,33134007,29151495]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean5part3 : (outputs 5 u5part3).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u5part4 : List ℕ := [28403960,47938671,46926283,44959292,46039968,43956159,42943771,40976780,34673350,45292433,43208624,42196236,40229245,33925815,29943303,43844516,41760707,40748319]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean5part4 : (outputs 5 u5part4).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u5part5 : List ℕ := [38781328,32477898,28495386,27747851,41787187,39703378]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean5part5 : (outputs 5 u5part5).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u5part6 : List ℕ := [38690990,36723999,30420569,26438057]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean5part6 : (outputs 5 u5part6).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u5part7 : List ℕ := [25690522]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean5part7 : (outputs 5 u5part7).all (fun q => !lowHit q)=true := by
  decide +kernel

private def u5part8 : List ℕ := [24242605]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def clean5part8 : (outputs 5 u5part8).all (fun q => !lowHit q)=true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def upperEq5 : clipped ups 5 0 48548800 = u5part0 ++ (u5part1 ++ (u5part2 ++ (u5part3 ++ (u5part4 ++ (u5part5 ++ (u5part6 ++ (u5part7 ++ (u5part8)))))))) := by
  decide +kernel

private theorem finalSafe5 : (outputs 5 (clipped ups 5 0 48548800)).all
    (fun q => !lowHit q)=true := by
  rw [upperEq5]
  simp only [outputs_append,List.all_append,clean5part0, clean5part1, clean5part2, clean5part3, clean5part4, clean5part5, clean5part6, clean5part7, clean5part8,Bool.and_self]

set_option maxRecDepth 10000 in
private theorem result : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H4 := by
  intro q lo hi low k lower upper high

  have rank : k=4 ∨ k=5 := by omega
  rcases rank with rfl | rfl
  · exact no_extra 4 q lo hi low high finalSafe4
  · exact no_extra 5 q lo hi low high finalSafe5

end Sparse148Arithmetic

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H4 := Sparse148Arithmetic.result
