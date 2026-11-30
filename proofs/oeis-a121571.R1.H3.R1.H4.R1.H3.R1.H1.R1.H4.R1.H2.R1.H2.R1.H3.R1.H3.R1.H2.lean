import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1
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


private def exactRows : List Row := [⟨205300874,154742504910676932442456064,492581276352512,159877786771652608⟩,⟨205376620,4835703424825504588365824,283674016743424,166633186212708352⟩,⟨205392079,154742504910676932476010496,492581242798080,159877786771652608⟩,⟨205602366,3542927783656840757248,72567768481792,58546795155816448⟩,⟨205963177,604536696783609427656704,1689141918040064,168884986026393600⟩,⟨206063267,604536696783609433948160,563224848105472,157625986957967360⟩,⟨206140470,604536696783609442336768,563224839716864,157625986957967360⟩,⟨206252494,80280230208783968632833,140741783330816,78812993478983680⟩,⟨206302973,80280230208783968641024,140741783322625,78812993478983680⟩,⟨206375771,9671406701049813659549696,70390219014144,49539595901075456⟩,⟨206386681,47223664828730811875328,439804651110416,87820192733724672⟩,⟨206482413,302821750714015999328288,281475010297856,78812993478983680⟩,⟨206565210,302821750714015999361024,281475010265120,78812993478983680⟩,⟨206860607,19342813114432201120808960,1688918613295104,60798594969501696⟩,⟨206964467,154742504910673118477942784,1556908464930816,387309567953862656⟩]

private def exactKeys : exactRows.map Row.q = [205300874,205376620,205392079,205602366,205963177,206063267,206140470,206252494,206302973,206375771,206386681,206482413,206565210,206860607,206964467] := by decide +kernel
private def exactValidity : exactRows.all (valid 205208119 206990967) = true := by decide +kernel

private theorem witnessed : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro q mem
  rw [← exactKeys] at mem
  obtain ⟨r,seen,eq⟩ := List.mem_map.mp mem
  rw [← eq]
  exact row_sound 205208119 206990967 r (List.all_eq_true.mp exactValidity r seen)

end R148Positive

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := R148Positive.witnessed
