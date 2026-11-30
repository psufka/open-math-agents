import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
open Finset
open scoped Classical

def H1 : Prop := let w := (fun i : ℕ => ((((List.range 764).filter (fun p => (0x220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a2880 : ℕ).testBit p)).map (fun p => p^4/240)).toArray)[i]?.getD 0); ∀ q : ℕ, q ∈ (let d := fun n : ℕ => ((0xc170b0fc560b15c958b0fc954b0fcb50b0fcd48b0fcf38b0fcf34b0fd12cb0fd320b0fd31cb0fd518b0fd708b0fd704b0fd8f4b0fd8f0b0fd8ecb0fdadcb0fdad8b0fdad4b0fdad0b0fdaccb0fdcc8b0fdac8b15dcc4b0fdcc0b0fdcbcb0fdcb8b0fdcb4b0fdcb0b0f : ℕ) >>> (7*n)) &&& 127; (List.range 30).flatMap (fun t => (List.range (d (4*t+1)-d (4*t))).map (fun i => w (i+d (4*t)) + w (d (4*t+2)) + w (d (4*t+3))))) ↔ (620756992 ≤ q ∧ q < 629145600 ∧ (fun a b q : ℕ => ∃ i j k : ℕ, a ≤ i ∧ i < b ∧ i < j ∧ j < k ∧ k < 132 ∧ w i + w j + w k = q) 15 22 q)

def H2 : Prop := let w := (fun i : ℕ => ((((List.range 764).filter (fun p => (0x220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a2880 : ℕ).testBit p)).map (fun p => p^4/240)).toArray)[i]?.getD 0); ∀ q : ℕ, q ∈ (let d := fun n : ℕ => ((0xc170f16c560f16c958d96c954f16cb50f16cd48f16cf38f16cf34f16d12cf16d320f16d31cf16d518f16d708f16d704f16d700f1dd8f4d96d8f0f16d8ecf16dadcd96dad8f16dad4f16dad0f16daccf16dcc8d96dac8f16dcc4f16dcc0f16dcbcf16dcb8f16dcb4f16dcb0f16dcacf1b : ℕ) >>> (7*n)) &&& 127; (List.range 32).flatMap (fun t => (List.range (d (4*t+1)-d (4*t))).map (fun i => w (i+d (4*t)) + w (d (4*t+2)) + w (d (4*t+3))))) ↔ (620756992 ≤ q ∧ q < 629145600 ∧ (fun a b q : ℕ => ∃ i j k : ℕ, a ≤ i ∧ i < b ∧ i < j ∧ j < k ∧ k < 132 ∧ w i + w j + w k = q) 22 30 q)

section Proof
private def digitPart (n : ℕ) (b : Bool) (xs : List ℕ) : List ℕ :=
  xs.filter (fun v => v.testBit n == b)

-- The absolute quotients in this proof are all below 2^30. At level zero
-- of our radix pass, a bucket may retain duplicate values.
private def radixOrder : ℕ → List ℕ → List ℕ
  | _, [] => []
  | _, [a] => [a]
  | 0, a::b::xs => a::b::xs
  | n+1, a::b::xs =>
    radixOrder n (digitPart n false (a::b::xs)) ++
    radixOrder n (digitPart n true (a::b::xs))

private theorem mem_radixOrder (n q : ℕ) (xs : List ℕ) :
    q ∈ radixOrder n xs ↔ q ∈ xs := by
  induction n generalizing xs with
  | zero => cases xs with
    | nil => rfl
    | cons a xs => cases xs <;> rfl
  | succ n ih =>
    cases xs with
    | nil => rfl
    | cons a xs => cases xs with
      | nil => rfl
      | cons b xs =>
        simp only [radixOrder,List.mem_append,ih,digitPart,List.mem_filter]
        cases q.testBit n <;> simp

private def adjacentUnique : List ℕ → List ℕ
  | [] => []
  | [a] => [a]
  | a::b::xs => if a=b then adjacentUnique (b::xs) else a::adjacentUnique (b::xs)

private theorem mem_adjacentUnique (q : ℕ) (xs : List ℕ) :
    q ∈ adjacentUnique xs ↔ q ∈ xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b xs =>
      by_cases eq : a=b
      · subst a
        simp only [adjacentUnique,if_true,ih,List.mem_cons]
        tauto
      · simp only [adjacentUnique,if_neg eq,List.mem_cons] at *
        tauto

private theorem aligned_mem (xs ys : List ℕ) (h : adjacentUnique (radixOrder 30 xs) = adjacentUnique (radixOrder 30 ys)) (q : ℕ) :
    q ∈ ys ↔ q ∈ xs := by
  have eq := congrArg (fun (zs : List ℕ) => q ∈ zs) h
  simpa only [mem_adjacentUnique,mem_radixOrder] using Iff.of_eq eq.symm

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in

theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2]
  dsimp only [H1] at h1
  dsimp only [H2] at h2
  let w := (fun i : ℕ => ((((List.range 764).filter (fun p => (0x220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a2880 : ℕ).testBit p)).map (fun p => p^4/240)).toArray)[i]?.getD 0)
  let out := (let d := fun n : ℕ => ((0xc170f0fc560f15c958d8fc954f0fcb50f0fcd48f0fcf38f0fcf34f0fd12cf0fd320f0fd31cf0fd518f0fd708f0fd704f0fd700f1dd8f4d8fd8f0f0fd8ecf0fdadcd8fdad8f0fdad4f0fdad0f0fdaccf0fdcc8d8fdac8f15dcc4f0fdcc0f0fdcbcf0fdcb8f0fdcb4f0fdcb0f0fdcacf1b : ℕ) >>> (7*n)) &&& 127; (List.range 32).flatMap (fun t => (List.range (d (4*t+1)-d (4*t))).map (fun i => w (i+d (4*t)) + w (d (4*t+2)) + w (d (4*t+3)))))
  let parts := ((let d := fun n : ℕ => ((0xc170b0fc560b15c958b0fc954b0fcb50b0fcd48b0fcf38b0fcf34b0fd12cb0fd320b0fd31cb0fd518b0fd708b0fd704b0fd8f4b0fd8f0b0fd8ecb0fdadcb0fdad8b0fdad4b0fdad0b0fdaccb0fdcc8b0fdac8b15dcc4b0fdcc0b0fdcbcb0fdcb8b0fdcb4b0fdcb0b0f : ℕ) >>> (7*n)) &&& 127; (List.range 30).flatMap (fun t => (List.range (d (4*t+1)-d (4*t))).map (fun i => w (i+d (4*t)) + w (d (4*t+2)) + w (d (4*t+3))))) ++ (let d := fun n : ℕ => ((0xc170f16c560f16c958d96c954f16cb50f16cd48f16cf38f16cf34f16d12cf16d320f16d31cf16d518f16d708f16d704f16d700f1dd8f4d96d8f0f16d8ecf16dadcd96dad8f16dad4f16dad0f16daccf16dcc8d96dac8f16dcc4f16dcc0f16dcbcf16dcb8f16dcb4f16dcb0f16dcacf1b : ℕ) >>> (7*n)) &&& 127; (List.range 32).flatMap (fun t => (List.range (d (4*t+1)-d (4*t))).map (fun i => w (i+d (4*t)) + w (d (4*t+2)) + w (d (4*t+3))))))
  have eqParts : adjacentUnique (radixOrder 30 parts) = adjacentUnique (radixOrder 30 out) := by decide +kernel
  have group_membership := aligned_mem parts out eqParts

  intro q
  change q ∈ out ↔ 620756992 ≤ q ∧ q < 629145600 ∧ _
  rw [group_membership q]
  simp only [parts,w,List.mem_append,h1 ,h2,List.append_nil]
  constructor
  · intro support
    rcases support with s|s <;>
      obtain ⟨l,r,i,j,k,lo,hi,ij,jk,kl,total⟩ := s <;>
      exact ⟨l,r,i,j,k,by omega,by omega,ij,jk,kl,total⟩
  · rintro ⟨l,r,i,j,k,lo,hi,ij,jk,kl,total⟩
    by_cases early : i < 22
    · exact Or.inl ⟨l,r,i,j,k,lo,early,ij,jk,kl,total⟩
    · exact Or.inr ⟨l,r,i,j,k,by omega,hi,ij,jk,kl,total⟩

end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
