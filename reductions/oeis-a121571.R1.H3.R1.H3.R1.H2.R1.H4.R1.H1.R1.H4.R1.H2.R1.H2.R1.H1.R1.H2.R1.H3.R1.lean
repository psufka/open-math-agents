import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
open Finset
open scoped Classical

def H1 : Prop := let w := (fun i : ℕ => ((((List.range 764).filter (fun p => (0x220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a2880 : ℕ).testBit p)).map (fun p => p^4/240)).toArray)[i]?.getD 0); ∀ q : ℕ, q ∈ (let d := fun n : ℕ => ((0xbf7929fc17129ec56129ec95529ecb5129ec9512a1cd4929ecf3921ecf3529ed12d29ed12929fd32119ed31d29ed51929ed3192a4d51529fd708f9ed70519ed70129ed8f0f9ed8ed29ed8e929fdad911edad521edad129edacd29edac929edcc521edac52a2dcc129edac12a4dcbd29edcb929edcb529edcb129edcad29edca92a1dca52a2dca12a4dc9d2a4 : ℕ) >>> (7*n)) &&& 127; (List.range 40).flatMap (fun t => (List.range (d (4*t+1)-d (4*t))).map (fun i => w (i+d (4*t)) + w (d (4*t+2)) + w (d (4*t+3))))) ↔ (620756992 ≤ q ∧ q < 629145600 ∧ (fun a b q : ℕ => ∃ i j k : ℕ, a ≤ i ∧ i < b ∧ i < j ∧ j < k ∧ k < 132 ∧ w i + w j + w k = q) 30 37 q)

def H2 : Prop := let w := (fun i : ℕ => ((((List.range 764).filter (fun p => (0x220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a2880 : ℕ).testBit p)).map (fun p => p^4/240)).toArray)[i]?.getD 0); ∀ q : ℕ, q ∈ (let d := fun n : ℕ => ((0xbf796a5c1713a5c16d6a7c3696a8c561625c75d6a5cb513a5c9516a5cb4d6accd495a5cd456a5cf354a5cf316acd12d4a5d1296a5d1256acd31d5a5d5193a5d3196a5d515625d3156acd5116abd701625d6fd6a7d8e9625d8e56a8d8e16aad8dd6abd8d96acdad13a5dacd5a5dac9625dac56a5dac16a5dcbd3a5dabd6a7dcb94a5dab96a7dcb5525dab56a9dcb15a5dab162bdcad5a5dca9525dca54a5dca1425dc9d3a5 : ℕ) >>> (7*n)) &&& 127; (List.range 47).flatMap (fun t => (List.range (d (4*t+1)-d (4*t))).map (fun i => w (i+d (4*t)) + w (d (4*t+2)) + w (d (4*t+3))))) ↔ (620756992 ≤ q ∧ q < 629145600 ∧ (fun a b q : ℕ => ∃ i j k : ℕ, a ≤ i ∧ i < b ∧ i < j ∧ j < k ∧ k < 132 ∧ w i + w j + w k = q) 37 45 q)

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

theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro h1 h2
  dsimp only [OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3]
  dsimp only [H1] at h1
  dsimp only [H2] at h2
  let w := (fun i : ℕ => ((((List.range 764).filter (fun p => (0x220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a2880 : ℕ).testBit p)).map (fun p => p^4/240)).toArray)[i]?.getD 0)
  let out := (let d := fun n : ℕ => ((0xbf7969fc17139ec16d6a7c3696a8c56161ec75d6a5c95529ecb5139ec9516a1cb4d6accd4959ecd456a5cf3921ecf3549ecf316acd12d49ed12969fd1256acd32119ed31d59ed51939ed3196a4d51561fd3156acd5116abd708f9ed70519ed70161ed6fd6a7d8f0f9ed8ed29ed8e961fd8e56a8d8e16aad8dd6abdad911ed8d96acdad521edad139edacd59edac961edcc521edac56a2dcc129edac16a4dcbd39edabd6a7dcb949edab96a7dcb551edab56a9dcb159edab162bdcad59edca9521dca54a2dca1424dc9d3a4 : ℕ) >>> (7*n)) &&& 127; (List.range 58).flatMap (fun t => (List.range (d (4*t+1)-d (4*t))).map (fun i => w (i+d (4*t)) + w (d (4*t+2)) + w (d (4*t+3)))))
  let parts := ((let d := fun n : ℕ => ((0xbf7929fc17129ec56129ec95529ecb5129ec9512a1cd4929ecf3921ecf3529ed12d29ed12929fd32119ed31d29ed51929ed3192a4d51529fd708f9ed70519ed70129ed8f0f9ed8ed29ed8e929fdad911edad521edad129edacd29edac929edcc521edac52a2dcc129edac12a4dcbd29edcb929edcb529edcb129edcad29edca92a1dca52a2dca12a4dc9d2a4 : ℕ) >>> (7*n)) &&& 127; (List.range 40).flatMap (fun t => (List.range (d (4*t+1)-d (4*t))).map (fun i => w (i+d (4*t)) + w (d (4*t+2)) + w (d (4*t+3))))) ++ (let d := fun n : ℕ => ((0xbf796a5c1713a5c16d6a7c3696a8c561625c75d6a5cb513a5c9516a5cb4d6accd495a5cd456a5cf354a5cf316acd12d4a5d1296a5d1256acd31d5a5d5193a5d3196a5d515625d3156acd5116abd701625d6fd6a7d8e9625d8e56a8d8e16aad8dd6abd8d96acdad13a5dacd5a5dac9625dac56a5dac16a5dcbd3a5dabd6a7dcb94a5dab96a7dcb5525dab56a9dcb15a5dab162bdcad5a5dca9525dca54a5dca1425dc9d3a5 : ℕ) >>> (7*n)) &&& 127; (List.range 47).flatMap (fun t => (List.range (d (4*t+1)-d (4*t))).map (fun i => w (i+d (4*t)) + w (d (4*t+2)) + w (d (4*t+3))))))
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
    by_cases early : i < 37
    · exact Or.inl ⟨l,r,i,j,k,lo,early,ij,jk,kl,total⟩
    · exact Or.inr ⟨l,r,i,j,k,by omega,hi,ij,jk,kl,total⟩

end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
