import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1
import Mathlib

namespace Sparse148Arithmetic
open Finset
open scoped Classical

def sums : List ℕ → ℕ → List ℕ
  | [], 0 => [0]
  | [], _+1 => []
  | _::_, 0 => [0]
  | w::ws,k+1 => sums ws (k+1) ++ (sums ws k).map (·+w)

def clipped : List ℕ → ℕ → ℕ → ℕ → List ℕ
  | _, 0, lo, hi => if lo=0 ∧ 0<hi then [0] else []
  | [], _+1, _, _ => []
  | w::ws, k+1, lo, hi =>
    clipped ws (k+1) lo hi ++
      (if w<hi then (clipped ws k (lo-w) (hi-w)).map (·+w) else [])

theorem clipped_iff (ws : List ℕ) (k lo hi q : ℕ) :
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


def v (i : ℕ) := (#[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823][i]?.getD 0)^4/240

theorem sums_eq (indices : List ℕ) (w : ℕ → ℕ) (k : ℕ) :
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

end Sparse148Arithmetic
namespace RankMinimum
open Finset Sparse148Arithmetic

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



private theorem minimumList (xs : List ℕ) (nodup : xs.Nodup) (f : ℕ → ℕ)
    (c k val : ℕ) (A : Finset ℕ)
    (asc : ∀ i ∈ A, f i ≤ c) (high : ∀ i ∈ (xs.toFinset \ A), c≤f i)
    (ac : A.card=k) (total : ∑ i ∈ A, f i = val)
    (s : List ℕ) (h : s∈xs.sublistsLen k) :
    val ≤ (s.map f).sum := by
  obtain ⟨sub,len⟩ := List.mem_sublistsLen.mp h
  have sd := List.Sublist.nodup sub nodup
  have sc : s.toFinset.card=k := (List.toFinset_card_of_nodup sd).trans len
  have bound := minimum_sum A s.toFinset f c asc
    (fun i hi => high i (Finset.mem_sdiff.mpr
      ⟨List.mem_toFinset.mpr (sub.subset (List.mem_toFinset.mp (Finset.mem_sdiff.mp hi).1)),
        (Finset.mem_sdiff.mp hi).2⟩)) (by rw [ac,sc])
  rw [total,List.sum_toFinset f sd] at bound
  exact bound

def costDown (i : ℕ) : ℕ := v 50-v i
def costUp (i : ℕ) : ℕ := v i-v 50

private def cheapD : Finset ℕ := (List.range' 49 2).toFinset
private def cheapU : Finset ℕ := (List.range' 51 2).toFinset

def floorD (t : List ℕ) (h : t∈(List.range 51).sublistsLen 2) :
    2482181 ≤ (t.map costDown).sum :=
  minimumList (List.range 51) List.nodup_range costDown 2482181 2 2482181 cheapD
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t h

def floorU (t : List ℕ) (h : t∈(List.range' 51 26).sublistsLen 2) :
    5035704 ≤ (t.map costUp).sum :=
  minimumList (List.range' 51 26) List.nodup_range' costUp 3396769 2 5035704 cheapU
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t h

end RankMinimum
namespace RankAbsence
open Sparse148Arithmetic
private abbrev cap : ℕ := 92763080
private abbrev rank : ℕ := 2
private def upper : List ℕ := (List.range' 51 26).map (fun i => v i-v 50)
private def P : List ℕ := ([249070791,249422399] : List ℕ)

private theorem cardinality_cost (q : ℕ) (inside : q∈P) : 156659319≤q ∧ q≤156659319+cap := by
  have alternatives : q=249070791 ∨ q=249422399 := by
    simpa only [P,List.mem_cons,List.not_mem_nil,or_false] using inside
  rcases alternatives with rfl | rfl <;> decide

private def down : List ℕ := [16538015,16537964,16537906,16537677,16537482,16536859,16535078,16534177,16530216,16526251,16523780,16517693,16505148,16487536,16480334,16454062,16432143,16419699,16375733,16340282,16276599,16169153,16104440,16069063,15991860,15949866,15858661,15454089,15310942,15070211,14982604,14484340,14371835,14006470,13596726,13297207,12805754,12260418,12066012,10992761,10756825,10262448,10003695,8279194,6233969,5474534,5079448,4257627,2942989,2482181,0]
private theorem downEq : (List.range 51).map (fun i => v 50-v i) = down := by decide +kernel
private def upperPairs : List ℕ := clipped upper rank 0 90280900
private def lowerPairs : List ℕ := sums down rank

private def demandPart0 (q : ℕ) : Bool := (if q < 8261858 then (if q < 5194115 then (if q < 3614918 then (if q < 2888172 then (if q < 2758698 then (if q < 2536564 then (q == 2505810) else (q == 2536564)) else (if q < 2857418 then (q == 2758698) else (q == 2857418))) else (if q < 3263310 then (if q < 3110306 then (q == 2888172) else (q == 3110306)) else (if q < 3352968 then (q == 3263310) else (q == 3352968)))) else (if q < 4159683 then (if q < 3808075 then (if q < 3704576 then (q == 3614918) else (q == 3704576)) else (if q < 4100503 then (q == 3808075) else (q == 4100503))) else (if q < 4842507 then (if q < 4452111 then (q == 4159683) else (q == 4452111)) else (if q < 5122049 then (q == 4842507) else (q == 5122049))))) else (if q < 7048686 then (if q < 5900028 then (if q < 5548420 then (if q < 5473657 then (q == 5194115) else (q == 5473657)) else (if q < 5854895 then (q == 5548420) else (q == 5854895))) else (if q < 6262835 then (if q < 6206503 then (q == 5900028) else (q == 6206503)) else (if q < 6614443 then (q == 6262835) else (q == 6614443)))) else (if q < 7824331 then (if q < 7605749 then (if q < 7400294 then (q == 7048686) else (q == 7400294)) else (if q < 7821886 then (q == 7605749) else (q == 7821886))) else (if q < 8173494 then (if q < 7957357 then (q == 7824331) else (q == 7957357)) else (if q < 8175939 then (q == 8173494) else (q == 8175939)))))) else (if q < 11126565 then (if q < 9931683 then (if q < 9160848 then (if q < 8809240 then (if q < 8613466 then (q == 8261858) else (q == 8613466)) else (if q < 9104561 then (q == 8809240) else (q == 9104561))) else (if q < 9852096 then (if q < 9456169 then (q == 9160848) else (q == 9456169)) else (if q < 9908140 then (q == 9852096) else (q == 9908140)))) else (if q < 10283291 then (if q < 10203704 then (if q < 10144207 then (q == 9931683) else (q == 10144207)) else (if q < 10259748 then (q == 10203704) else (q == 10259748))) else (if q < 10774957 then (if q < 10495815 then (q == 10283291) else (q == 10495815)) else (if q < 10920528 then (q == 10774957) else (q == 10920528))))) else (if q < 12791752 then (if q < 11651621 then (if q < 11300013 then (if q < 11272136 then (q == 11126565) else (q == 11272136)) else (if q < 11336501 then (q == 11300013) else (q == 11336501))) else (if q < 11902041 then (if q < 11688109 then (q == 11651621) else (q == 11688109)) else (if q < 12253649 then (q == 11902041) else (q == 12253649)))) else (if q < 13357342 then (if q < 13143360 then (if q < 12887519 then (q == 12791752) else (q == 12887519)) else (if q < 13239127 then (q == 13143360) else (q == 13239127))) else (if q < 13657954 then (if q < 13539287 then (q == 13357342) else (q == 13539287)) else (if q < 13708950 then (q == 13657954) else (q == 13708950)))))))
private def demandPart1 (q : ℕ) : Bool := (if q < 19542557 then (if q < 17044533 then (if q < 14987204 then (if q < 14202725 then (if q < 14013451 then (if q < 14009562 then (q == 13890895) else (q == 14009562)) else (if q < 14125316 then (q == 14013451) else (q == 14125316))) else (if q < 14476924 then (if q < 14365059 then (q == 14202725) else (q == 14365059)) else (if q < 14554333 then (q == 14476924) else (q == 14554333)))) else (if q < 15895800 then (if q < 15338812 then (if q < 15062772 then (q == 14987204) else (q == 15062772)) else (if q < 15414380 then (q == 15338812) else (q == 15414380))) else (if q < 16286534 then (if q < 16247408 then (q == 15895800) else (q == 16247408)) else (if q < 16638142 then (q == 16286534) else (q == 16638142))))) else (if q < 18107828 then (if q < 17653634 then (if q < 17396141 then (if q < 17298922 then (q == 17044533) else (q == 17298922)) else (if q < 17650530 then (q == 17396141) else (q == 17650530))) else (if q < 18005242 then (if q < 17700642 then (q == 17653634) else (q == 17700642)) else (if q < 18052250 then (q == 18005242) else (q == 18052250)))) else (if q < 19066455 then (if q < 18714847 then (if q < 18459436 then (q == 18107828) else (q == 18459436)) else (if q < 18855363 then (q == 18714847) else (q == 18855363))) else (if q < 19206971 then (if q < 19190949 then (q == 19066455) else (q == 19190949)) else (if q < 19265913 then (q == 19206971) else (q == 19265913)))))) else (if q < 22360609 then (if q < 21340825 then (if q < 20303280 then (if q < 19617521 then (if q < 19582991 then (q == 19542557) else (q == 19582991)) else (if q < 19934599 then (q == 19617521) else (q == 19934599))) else (if q < 20798656 then (if q < 20654888 then (q == 20303280) else (q == 20654888)) else (if q < 21150264 then (q == 20798656) else (q == 21150264)))) else (if q < 21811044 then (if q < 21692433 then (if q < 21597844 then (q == 21340825) else (q == 21597844)) else (if q < 21731145 then (q == 21692433) else (q == 21731145))) else (if q < 22082753 then (if q < 21949452 then (q == 21811044) else (q == 21949452)) else (if q < 22162652 then (q == 22082753) else (q == 22162652))))) else (if q < 23681653 then (if q < 23173461 then (if q < 23002662 then (if q < 22712217 then (q == 22360609) else (q == 22712217)) else (if q < 23016718 then (q == 23002662) else (q == 23016718))) else (if q < 23368326 then (if q < 23354270 then (q == 23173461) else (q == 23354270)) else (if q < 23525069 then (q == 23368326) else (q == 23525069)))) else (if q < 24129643 then (if q < 23920996 then (if q < 23778035 then (q == 23681653) else (q == 23778035)) else (if q < 24033261 then (q == 23920996) else (q == 24033261))) else (if q < 24694041 then (if q < 24272604 then (q == 24129643) else (q == 24272604)) else (if q < 24899067 then (q == 24694041) else (q == 24899067)))))))
private def demandPart2 (q : ℕ) : Bool := (if q < 31754844 then (if q < 28065850 then (if q < 26098859 then (if q < 25438079 then (if q < 25250675 then (if q < 25086471 then (q == 25045649) else (q == 25086471)) else (if q < 25368913 then (q == 25250675) else (q == 25368913))) else (if q < 25720521 then (if q < 25569343 then (q == 25438079) else (q == 25569343)) else (if q < 25920951 then (q == 25720521) else (q == 25920951)))) else (if q < 27008509 then (if q < 26656901 then (if q < 26450467 then (q == 26098859) else (q == 26450467)) else (if q < 26661032 then (q == 26656901) else (q == 26661032))) else (if q < 27426242 then (if q < 27012640 then (q == 27008509) else (q == 27012640)) else (if q < 27777850 then (q == 27426242) else (q == 27777850))))) else (if q < 30022643 then (if q < 29551855 then (if q < 28417458 then (if q < 28082351 then (q == 28065850) else (q == 28082351)) else (if q < 28433959 then (q == 28417458) else (q == 28433959))) else (if q < 29903463 then (if q < 29671035 then (q == 29551855) else (q == 29671035)) else (if q < 29964700 then (q == 29903463) else (q == 29964700)))) else (if q < 30433073 then (if q < 30299390 then (if q < 30081465 then (q == 30022643) else (q == 30081465)) else (if q < 30316308 then (q == 30299390) else (q == 30316308))) else (if q < 31722534 then (if q < 30650998 then (q == 30433073) else (q == 30650998)) else (if q < 31747307 then (q == 31722534) else (q == 31747307)))))) else (if q < 34720888 then (if q < 33397306 then (if q < 32767232 then (if q < 32098915 then (if q < 32074142 then (q == 31754844) else (q == 32074142)) else (if q < 32106452 then (q == 32098915) else (q == 32106452))) else (if q < 33118840 then (if q < 32964462 then (q == 32767232) else (q == 32964462)) else (if q < 33316070 then (q == 33118840) else (q == 33316070)))) else (if q < 34156244 then (if q < 33804636 then (if q < 33748914 then (q == 33397306) else (q == 33748914)) else (if q < 34063977 then (q == 33804636) else (q == 34063977))) else (if q < 34415585 then (if q < 34369280 then (q == 34156244) else (q == 34369280)) else (if q < 34460745 then (q == 34415585) else (q == 34460745))))) else (if q < 36259429 then (if q < 35085831 then (if q < 34811512 then (if q < 34734223 then (q == 34720888) else (q == 34734223)) else (if q < 34812353 then (q == 34811512) else (q == 34812353))) else (if q < 35481115 then (if q < 35163120 then (q == 35085831) else (q == 35163120)) else (if q < 35832723 then (q == 35481115) else (q == 35832723)))) else (if q < 36694702 then (if q < 36493503 then (if q < 36343094 then (q == 36259429) else (q == 36343094)) else (if q < 36611037 then (q == 36493503) else (q == 36611037))) else (if q < 36946974 then (if q < 36845111 then (q == 36694702) else (q == 36845111)) else (if q < 37298582 then (q == 36946974) else (q == 37298582)))))))
private def demandPart3 (q : ℕ) : Bool := (if q < 43612290 then (if q < 40547244 then (if q < 38703400 then (if q < 38351792 then (if q < 38100928 then (if q < 38046117 then (q == 37694509) else (q == 38046117)) else (if q < 38316758 then (q == 38100928) else (q == 38316758))) else (if q < 38460494 then (if q < 38452536 then (q == 38351792) else (q == 38452536)) else (if q < 38668366 then (q == 38460494) else (q == 38668366)))) else (if q < 39142426 then (if q < 38972867 then (if q < 38812102 then (q == 38703400) else (q == 38812102)) else (if q < 39099327 then (q == 38972867) else (q == 39099327))) else (if q < 39450935 then (if q < 39324475 then (q == 39142426) else (q == 39324475)) else (if q < 39494034 then (q == 39450935) else (q == 39494034))))) else (if q < 41855864 then (if q < 41199755 then (if q < 40898852 then (if q < 40855216 then (q == 40547244) else (q == 40855216)) else (if q < 41037653 then (q == 40898852) else (q == 41037653))) else (if q < 41389261 then (if q < 41206824 then (q == 41199755) else (q == 41206824)) else (if q < 41551363 then (q == 41389261) else (q == 41551363)))) else (if q < 42956181 then (if q < 42604573 then (if q < 42207472 then (q == 41855864) else (q == 42207472)) else (if q < 42613050 then (q == 42604573) else (q == 42613050))) else (if q < 43260682 then (if q < 42964658 then (q == 42956181) else (q == 42964658)) else (if q < 43421005 then (q == 43260682) else (q == 43421005)))))) else (if q < 46400384 then (if q < 45115532 then (if q < 44433393 then (if q < 43772613 then (if q < 43738213 then (q == 43612290) else (q == 43738213)) else (if q < 44089821 then (q == 43772613) else (q == 44089821))) else (if q < 44785001 then (if q < 44763924 then (q == 44433393) else (q == 44763924)) else (if q < 45020165 then (q == 44785001) else (q == 45020165)))) else (if q < 45496047 then (if q < 45371773 then (if q < 45143031 then (q == 45115532) else (q == 45143031)) else (if q < 45494639 then (q == 45371773) else (q == 45494639))) else (if q < 45847655 then (if q < 45767700 then (q == 45496047) else (q == 45767700)) else (if q < 46119308 then (q == 45847655) else (q == 46119308))))) else (if q < 48484193 then (if q < 46900865 then (if q < 46751992 then (if q < 46517202 then (q == 46400384) else (q == 46517202)) else (if q < 46868810 then (q == 46751992) else (q == 46868810))) else (if q < 47252473 then (if q < 47215617 then (q == 46900865) else (q == 47215617)) else (if q < 47567225 then (q == 47252473) else (q == 47567225)))) else (if q < 49272946 then (if q < 48835801 then (if q < 48746436 then (q == 48484193) else (q == 48746436)) else (if q < 49098044 then (q == 48835801) else (q == 49098044))) else (if q < 49496581 then (if q < 49493971 then (q == 49272946) else (q == 49493971)) else (if q < 49624554 then (q == 49496581) else (q == 49624554)))))))
private def demandPart4 (q : ℕ) : Bool := (if q < 59121743 then (if q < 54787623 then (if q < 52703814 then (if q < 50941888 then (if q < 49929055 then (if q < 49848189 then (q == 49845579) else (q == 49848189)) else (if q < 50280663 then (q == 49929055) else (q == 50280663))) else (if q < 51811404 then (if q < 51293496 then (q == 50941888) else (q == 51293496)) else (if q < 52163012 then (q == 51811404) else (q == 52163012)))) else (if q < 53569238 then (if q < 53055422 then (if q < 52999217 then (q == 52703814) else (q == 52999217)) else (if q < 53350825 then (q == 53055422) else (q == 53350825))) else (if q < 53920846 then (if q < 53655326 then (q == 53569238) else (q == 53655326)) else (if q < 54006934 then (q == 53920846) else (q == 54006934))))) else (if q < 57295509 then (if q < 55889283 then (if q < 55537675 then (if q < 55139231 then (q == 54787623) else (q == 55139231)) else (if q < 55800011 then (q == 55537675) else (q == 55800011))) else (if q < 56686326 then (if q < 56151619 then (q == 55889283) else (q == 56151619)) else (if q < 57037934 then (q == 56686326) else (q == 57037934)))) else (if q < 57785469 then (if q < 57647117 then (if q < 57433861 then (q == 57295509) else (q == 57433861)) else (if q < 57767002 then (q == 57647117) else (q == 57767002))) else (if q < 58770135 then (if q < 58118610 then (q == 57785469) else (q == 58118610)) else (if q < 58881778 then (q == 58770135) else (q == 58881778)))))) else (if q < 62101122 then (if q < 60939107 then (if q < 59869278 then (if q < 59517670 then (if q < 59233386 then (q == 59121743) else (q == 59233386)) else (if q < 59782523 then (q == 59517670) else (q == 59782523))) else (if q < 60530058 then (if q < 60134131 then (q == 59869278) else (q == 60134131)) else (if q < 60881666 then (q == 60530058) else (q == 60881666)))) else (if q < 61595216 then (if q < 61290715 then (if q < 60965587 then (q == 60939107) else (q == 60965587)) else (if q < 61317195 then (q == 61290715) else (q == 61317195))) else (if q < 61946824 then (if q < 61749514 then (q == 61595216) else (q == 61749514)) else (if q < 61977975 then (q == 61946824) else (q == 61977975))))) else (if q < 63829173 then (if q < 63022916 then (if q < 62497049 then (if q < 62329583 then (q == 62101122) else (q == 62329583)) else (if q < 62848657 then (q == 62497049) else (q == 62848657))) else (if q < 63477565 then (if q < 63374524 then (q == 63022916) else (q == 63374524)) else (if q < 63679025 then (q == 63477565) else (q == 63679025)))) else (if q < 64296574 then (if q < 64030633 then (if q < 63944966 then (q == 63829173) else (q == 63944966)) else (if q < 64035304 then (q == 64030633) else (q == 64035304))) else (if q < 64691413 then (if q < 64386912 then (q == 64296574) else (q == 64386912)) else (if q < 65043021 then (q == 64691413) else (q == 65043021)))))))
private def demandPart5 (q : ℕ) : Bool := (if q < 74844183 then (if q < 68683204 then (if q < 66925370 then (if q < 66002295 then (if q < 65587007 then (if q < 65561374 then (q == 65235399) else (q == 65561374)) else (if q < 65912982 then (q == 65587007) else (q == 65912982))) else (if q < 66573762 then (if q < 66353903 then (q == 66002295) else (q == 66353903)) else (if q < 66658404 then (q == 66573762) else (q == 66658404)))) else (if q < 68052944 then (if q < 67319208 then (if q < 67010012 then (q == 66925370) else (q == 67010012)) else (if q < 67670816 then (q == 67319208) else (q == 67670816))) else (if q < 68404552 then (if q < 68331596 then (q == 68052944) else (q == 68331596)) else (if q < 68540753 then (q == 68404552) else (q == 68540753))))) else (if q < 72305725 then (if q < 70248396 then (if q < 68892361 then (if q < 68800479 then (q == 68683204) else (q == 68800479)) else (if q < 69152087 then (q == 68892361) else (q == 69152087))) else (if q < 70600004 then (if q < 70298587 then (q == 70248396) else (q == 70298587)) else (if q < 70650195 then (q == 70600004) else (q == 70650195)))) else (if q < 73134599 then (if q < 72782991 then (if q < 72657333 then (q == 72305725) else (q == 72657333)) else (if q < 72961834 then (q == 72782991) else (q == 72961834))) else (if q < 74230908 then (if q < 73313442 then (q == 73134599) else (q == 73313442)) else (if q < 74582516 then (q == 74230908) else (q == 74582516)))))) else (if q < 78835297 then (if q < 76953625 then (if q < 76288237 then (if q < 75195791 then (if q < 74978443 then (q == 74844183) else (q == 74978443)) else (if q < 75330051 then (q == 75195791) else (q == 75330051))) else (if q < 76639845 then (if q < 76602017 then (q == 76288237) else (q == 76602017)) else (if q < 76944346 then (q == 76639845) else (q == 76944346)))) else (if q < 77691881 then (if q < 77295954 then (if q < 77035772 then (q == 76953625) else (q == 77035772)) else (if q < 77387380 then (q == 77295954) else (q == 77387380))) else (if q < 78483689 then (if q < 78043489 then (q == 77691881) else (q == 78043489)) else (if q < 78826695 then (q == 78483689) else (q == 78826695))))) else (if q < 81022147 then (if q < 79574230 then (if q < 79178303 then (if q < 79139798 then (q == 78835297) else (q == 79139798)) else (if q < 79491406 then (q == 79178303) else (q == 79491406))) else (if q < 80584529 then (if q < 79925838 then (q == 79574230) else (q == 79925838)) else (if q < 80936137 then (q == 80584529) else (q == 80936137)))) else (if q < 81548735 then (if q < 81332064 then (if q < 81197127 then (q == 81022147) else (q == 81197127)) else (if q < 81373755 then (q == 81332064) else (q == 81373755))) else (if q < 82779981 then (if q < 81683672 then (q == 81548735) else (q == 81683672)) else (if q < 83079476 then (q == 82779981) else (q == 83079476)))))))
private def demandPart6 (q : ℕ) : Bool := (if q < 85188918 then (if q < 83735585 then (if q < 83431084 then (q == 83131589) else (q == 83431084)) else (if q < 84087193 then (q == 83735585) else (if q < 84837310 then (q == 84087193) else (q == 84837310)))) else (if q < 85845027 then (if q < 85493419 then (q == 85188918) else (q == 85493419)) else (if q < 87375768 then (q == 85845027) else (if q < 87727376 then (q == 87375768) else (q == 87727376)))))
private def demand (q : ℕ) : Bool := (if q < 37694509 then (if q < 13890895 then demandPart0 q else (if q < 25045649 then demandPart1 q else demandPart2 q)) else (if q < 65235399 then (if q < 49845579 then demandPart3 q else demandPart4 q) else (if q < 83131589 then demandPart5 q else demandPart6 q)))

private def needed (u : ℕ) : Bool :=
  P.all (fun q => decide (q < 156659319+u+2482181) || demand (q-156659319-u))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem highOK : upperPairs.all needed=true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem lowOK : lowerPairs.all (fun d => !demand d)=true := by decide +kernel

set_option maxRecDepth 8000 in
private theorem no_rank (q : ℕ) (hq : q∈P) :
    ¬ ∃ l ∈ (List.range 51).sublistsLen rank, ∃ h ∈ (List.range' 51 26).sublistsLen rank,
      q=156659319+(l.map (fun i => v 50-v i)).sum+(h.map (fun i => v i-v 50)).sum := by
  rintro ⟨l,hl,h,hh,eq⟩
  let d := (l.map (fun i => v 50-v i)).sum
  let u := (h.map (fun i => v i-v 50)).sum
  have total : q=156659319+d+u := eq
  have ⟨_,limit⟩ := cardinality_cost q hq
  have minimum : 2482181≤d := RankMinimum.floorD l hl
  change q≤156659319+92763080 at limit
  have hd : d∈lowerPairs := by
    unfold lowerPairs
    rw [← downEq,sums_eq]
    exact List.mem_map.mpr ⟨l,hl,rfl⟩
  have hu : u∈sums upper rank := by
    rw [upper,sums_eq]
    exact List.mem_map.mpr ⟨h,hh,rfl⟩
  have upperMember : u∈upperPairs :=
    (clipped_iff _ _ _ _ _).mpr ⟨Nat.zero_le _,by omega,hu⟩
  have covers := List.all_eq_true.mp highOK u upperMember
  change P.all (fun q => decide (q < 156659319+u+2482181) || demand (q-156659319-u))=true at covers
  have wanted := List.all_eq_true.mp covers q hq
  have large : ¬ q<156659319+u+2482181 := by omega
  have absent := List.all_eq_true.mp lowOK d hd
  rw [decide_eq_false large, Bool.false_or, show q-156659319-u=d by omega] at wanted
  rw [wanted] at absent
  exact Bool.noConfusion absent

theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
  exact no_rank
end RankAbsence

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := RankAbsence.answer
