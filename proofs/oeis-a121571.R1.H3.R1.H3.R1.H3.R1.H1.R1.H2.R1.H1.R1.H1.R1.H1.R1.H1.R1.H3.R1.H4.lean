import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
import Mathlib

namespace Ordered85
open Finset
open scoped Classical

private def primesTable : Array ℕ := #[ 7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673]
private def cost (i : ℕ) := (primesTable[i]?.getD 0)^4/240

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
