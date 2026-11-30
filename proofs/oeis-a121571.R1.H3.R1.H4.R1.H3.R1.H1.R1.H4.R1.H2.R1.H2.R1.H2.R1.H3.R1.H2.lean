import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

namespace R148Positive
open Finset

private def v (i : ℕ) : ℕ := (#[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823][i]?.getD 0)^4/240
private def cut (xs : List ℕ) (mask : ℕ) := xs.filter (fun i => mask.testBit i)

private theorem cut_mem (xs : List ℕ) (mask : ℕ) :
    cut xs mask ∈ xs.sublistsLen (cut xs mask).length :=
  List.mem_sublistsLen.mpr ⟨List.filter_sublist,rfl⟩

private structure Row where
  q : ℕ
  lowMask : ℕ
  omittedMask : ℕ
  addedMask : ℕ

private def valid (lo hi : ℕ) (r : Row) : Bool :=
  let t := cut (List.range 88) r.lowMask
  let a := cut (List.range 51) r.omittedMask
  let b := cut (List.range' 51 17) r.addedMask
  decide (lo ≤ r.q ∧ r.q < hi ∧
    t.length = 3 ∧ r.q = (t.map v).sum + 2 ∧
    a.length ≤ 5 ∧ b.length=a.length ∧
      r.q=156659319 + (a.map (fun i => v 50-v i)).sum + (b.map (fun i => v i-v 50)).sum)

private theorem row_sound (lo hi : ℕ) (r : Row) (check : valid lo hi r=true) :
    (lo≤r.q ∧ r.q<hi) ∧
    (∃ t ∈ (List.range 88).sublistsLen 3, r.q=(t.map v).sum+2) ∧
    (∃ k≤5, ∃ a ∈ (List.range 51).sublistsLen k, ∃ b ∈ (List.range' 51 17).sublistsLen k,
      r.q=156659319+(a.map (fun i => v 50-v i)).sum+(b.map (fun i => v i-v 50)).sum) := by
  unfold valid at check
  obtain ⟨lower,upper,size,low,cap,equal,high⟩ := of_decide_eq_true check
  refine ⟨⟨lower,upper⟩,⟨_,?_,low⟩,⟨_,cap,_,cut_mem _ _,_,?_,high⟩⟩
  · rw [← size]
    exact cut_mem _ _
  · rw [← equal]
    exact cut_mem _ _


private def exactRows : List Row := [⟨197254536,2660942832632602820608,846623953387520,225179981368524800⟩,⟨197256605,77371252455337366692823044,1128098997207040,78812993478983680⟩,⟨197750982,77371252455338466204450820,1126999485579264,78812993478983680⟩,⟨197935850,77371252455337366759931904,1128098930098180,78812993478983680⟩,⟨198237905,9671406701032225768472576,87978110091264,49539595901075456⟩,⟨198380674,154742504910672534362554368,564049599266816,42784196460019712⟩,⟨198430227,77371252455338466271559680,1126999418470404,78812993478983680⟩,⟨198451585,154742504910672534363439616,1337006139375616,4622945017495814144⟩,⟨198547376,154742504910672534364487684,17314086912,76561193665298432⟩]

private def exactKeys : exactRows.map Row.q = [197254536,197256605,197750982,197935850,198237905,198380674,198430227,198451585,198547376] := by decide +kernel
private def exactValidity : exactRows.all (valid 196898389 198602359) = true := by decide +kernel

private theorem witnessed : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro q mem
  rw [← exactKeys] at mem
  obtain ⟨r,seen,eq⟩ := List.mem_map.mp mem
  rw [← eq]
  exact row_sound 196898389 198602359 r (List.all_eq_true.mp exactValidity r seen)

end R148Positive

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := R148Positive.witnessed
