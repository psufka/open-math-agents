import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
import Mathlib

namespace Ordered85
open Finset
open scoped Classical

private def primesTable : Array ℕ := #[ 7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673]
private def cost (i : ℕ) := (primesTable[i]?.getD 0)^4/240

private def points : List ℕ := (((List.range 378).foldl (fun (s : ℕ × List ℕ) i => let x := s.1 + ((0x90db6000d846a7d130c700d92b0682044a0ff0243fc1099f0fe4144d08314e0a81e86104c11cc08390c20343e03202a0ec1501a0cc0e8198060e4138019ba0a21a00ba0b0d80709e88402e1e03b15f0440245d02a01e0185303a0662d0da0220d81995106d0a401c078080761ac0a0342340a4368a62101940087627e5081b8bf1940f822882130be41304004c7b4348a000c1b4ae0520e23941d033036728528880761c81e0370740cc2c15f08025c1b0492323943ba8b0a61a4188792287201e8f30fa2743a02c13e5b06d04511a1103382808a0c81d09d0f01d89e8041562d43981b2265044a82e1ca0e8198aa1f40a0550360820b45d1713c216496a10018580bc2b71b03b01f1051540d01a80e52e055441321001741e9061421c81008614a28040c550266d004a4a2201dc6281c12e2401b0dd1681c4b10fc0562746581500228008a85352bd8111432263482e94321801c13847160184c186c15421c1391c0b42e40c8c31001941d02401e1041d82f0560b8060330221d41003a01809d9882428f2c0120650d03a00b8713222510c84603e1480301107e030412230743a58c89418a3057285c0161f8ce0210ca1c03181219017c4725d02c1a0070240fc16c360810da1485088600e3480e8c31ca0e81980a0ca0a97b05b10c0088199d1581018881c3aa024082960ae3708901c4301ec278d609c6d036116134970631b30c65c010873 >>> (11*i)) &&& 2047); (x,x::s.2)) (0,[])).2)

private def between (a b : ℕ) : List ℕ := (List.range (b-a)).map (a+·)

private theorem mem_between (a b i : ℕ) : i∈between a b ↔ a≤i ∧ i<b := by
  unfold between
  constructor
  · intro h
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    have size := List.mem_range.mp hj
    omega
  · intro h
    exact List.mem_map.mpr ⟨i-a,List.mem_range.mpr (by omega),by omega⟩


private def wstep (i : ℕ) := decide (cost i≤cost (i+1))
private theorem adjacent : (List.range 118).all wstep = true := by decide +kernel
private theorem increasing (i j : ℕ) (ordered : i≤j) (last : j<119) : cost i≤cost j := by
  induction j generalizing i with
  | zero =>
      have : i=0 := by omega
      subst i
      exact le_rfl
  | succ j ih =>
      by_cases same : i=j+1
      · rw [same]
      · have le : cost j≤cost (j+1) := of_decide_eq_true
          (List.all_eq_true.mp adjacent j (List.mem_range.mpr (by omega)))
        exact (ih i (by omega) (by omega)).trans le

private theorem first : cost 87+cost 88+cost 89+cost 90=894063198 := by decide +kernel

set_option maxRecDepth 10000 in
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H4 := by
  intro i j k l start stop ij jk kl endL left right
  change cost i+cost j+cost k+cost l<864092160 at right
  have a := increasing 87 i start (by omega)
  have b := increasing 88 j (by omega) (by omega)
  have c := increasing 89 k (by omega) (by omega)
  have d := increasing 90 l (by omega) endL
  have baseline := first
  have impossible : False := by omega
  exact impossible.elim
end Ordered85
theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H4 := Ordered85.answer
