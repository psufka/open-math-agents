import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
open Finset
open scoped Classical

def H1 : Prop := let w := (fun i : ℕ => ((((List.range 764).filter (fun p => (0x220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a2880 : ℕ).testBit p)).map (fun p => p^4/240)).toArray)[i]?.getD 0); ∀ q : ℕ, q ∈ (let d := fun n : ℕ => ((0xc170380c958380c954380cb50380cd48380cf38380cf34380d12c380d320380d31c380d518380d708380d704380d8f4380d8f0380d8ec380dadc380dad8380dad4380dad0380dacc380dcc8380dcc4380dcc0380dcbc380dcb8380dcb4380dcb0380 : ℕ) >>> (7*n)) &&& 127; (List.range 28).flatMap (fun t => (List.range (d (4*t+1)-d (4*t))).map (fun i => w (i+d (4*t)) + w (d (4*t+2)) + w (d (4*t+3))))) ↔ (620756992 ≤ q ∧ q < 629145600 ∧ (fun a b q : ℕ => ∃ i j k : ℕ, a ≤ i ∧ i < b ∧ i < j ∧ j < k ∧ k < 132 ∧ w i + w j + w k = q) 0 7 q)

def H2 : Prop := let w := (fun i : ℕ => ((((List.range 764).filter (fun p => (0x220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a2880 : ℕ).testBit p)).map (fun p => p^4/240)).toArray)[i]?.getD 0); ∀ q : ℕ, q ∈ (let d := fun n : ℕ => ((0xc170787c958787c954787cb50787cd48787cf38787cf34787d12c787d320787d31c787d518787d708787d704787d8f4787d8f0787d8ec787dadc787dad8787dad4787dad0787dacc787dcc8787dcc4787dcc0787dcbc787dcb8787dcb4787dcb0787 : ℕ) >>> (7*n)) &&& 127; (List.range 28).flatMap (fun t => (List.range (d (4*t+1)-d (4*t))).map (fun i => w (i+d (4*t)) + w (d (4*t+2)) + w (d (4*t+3))))) ↔ (620756992 ≤ q ∧ q < 629145600 ∧ (fun a b q : ℕ => ∃ i j k : ℕ, a ≤ i ∧ i < b ∧ i < j ∧ j < k ∧ k < 132 ∧ w i + w j + w k = q) 7 15 q)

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

theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2
  dsimp only [OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1]
  dsimp only [H1] at h1
  dsimp only [H2] at h2
  let w := (fun i : ℕ => ((((List.range 764).filter (fun p => (0x220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a2880 : ℕ).testBit p)).map (fun p => p^4/240)).toArray)[i]?.getD 0)
  let out := (let d := fun n : ℕ => ((0xc170780c958780c954780cb50780cd48780cf38780cf34780d12c780d320780d31c780d518780d708780d704780d8f4780d8f0780d8ec780dadc780dad8780dad4780dad0780dacc780dcc8780dcc4780dcc0780dcbc780dcb8780dcb4780dcb0780 : ℕ) >>> (7*n)) &&& 127; (List.range 28).flatMap (fun t => (List.range (d (4*t+1)-d (4*t))).map (fun i => w (i+d (4*t)) + w (d (4*t+2)) + w (d (4*t+3)))))
  let parts := ((let d := fun n : ℕ => ((0xc170380c958380c954380cb50380cd48380cf38380cf34380d12c380d320380d31c380d518380d708380d704380d8f4380d8f0380d8ec380dadc380dad8380dad4380dad0380dacc380dcc8380dcc4380dcc0380dcbc380dcb8380dcb4380dcb0380 : ℕ) >>> (7*n)) &&& 127; (List.range 28).flatMap (fun t => (List.range (d (4*t+1)-d (4*t))).map (fun i => w (i+d (4*t)) + w (d (4*t+2)) + w (d (4*t+3))))) ++ (let d := fun n : ℕ => ((0xc170787c958787c954787cb50787cd48787cf38787cf34787d12c787d320787d31c787d518787d708787d704787d8f4787d8f0787d8ec787dadc787dad8787dad4787dad0787dacc787dcc8787dcc4787dcc0787dcbc787dcb8787dcb4787dcb0787 : ℕ) >>> (7*n)) &&& 127; (List.range 28).flatMap (fun t => (List.range (d (4*t+1)-d (4*t))).map (fun i => w (i+d (4*t)) + w (d (4*t+2)) + w (d (4*t+3))))))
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
    by_cases early : i < 7
    · exact Or.inl ⟨l,r,i,j,k,lo,early,ij,jk,kl,total⟩
    · exact Or.inr ⟨l,r,i,j,k,by omega,hi,ij,jk,kl,total⟩

end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
