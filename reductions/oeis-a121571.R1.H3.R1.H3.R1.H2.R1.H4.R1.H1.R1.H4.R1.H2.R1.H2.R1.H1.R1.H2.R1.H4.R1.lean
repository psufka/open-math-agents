import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1
open Finset
open scoped Classical

def H1 : Prop := let w := (fun i : ℕ => ((((List.range 764).filter (fun p => (0x220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a2880 : ℕ).testBit p)).map (fun p => p^4/240)).toArray)[i]?.getD 0); ∀ q : ℕ, q ∈ (let d := fun n : ℕ => ((0xc16d8adc3698adc169b35c365ab0c75d82dc55db35c759a2dc755b31c751b35cb4d9adc94db32cb49b33cd4582dcd41ab0cd3db32cf319adcf2db34d125a2dd121b32d11db34d3197add3159add51192dd311b32d50dab0d30db34d509b32d505b33d6fd82dd6f9ab0d6f5b32d6f1b32d6edb33d8e592dd8e192dd8dd92dd8d9a2dd8d5a2dd8d1a30d8cd9b2dac572ddac17addabd7addab972d : ℕ) >>> (7*n)) &&& 127; (List.range 44).flatMap (fun t => (List.range (d (4*t+1)-d (4*t))).map (fun i => w (i+d (4*t)) + w (d (4*t+2)) + w (d (4*t+3))))) ↔ (620756992 ≤ q ∧ q < 629145600 ∧ (fun a b q : ℕ => ∃ i j k : ℕ, a ≤ i ∧ i < b ∧ i < j ∧ j < k ∧ k < 132 ∧ w i + w j + w k = q) 45 54 q)

def H2 : Prop := let w := (fun i : ℕ => ((((List.range 764).filter (fun p => (0x220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a2880 : ℕ).testBit p)).map (fun p => p^4/240)).toArray)[i]?.getD 0); ∀ q : ℕ, q ∈ (let d := fun n : ℕ => ((0xbf75e3abd75fbbbf7203fbd7203fc169d36c165e3ac361dbac16203fc55dd36c35e03fc559dbac555ebbc751d36c551fbcc94dbb6c74df3bcb49c36c949db7c74a03ecb45db7c945e3ac74603fcb41ebbc941fbccd3dbb6cb3dfbbc93dfbecd39dbacb3a03fcd35e3acb3603fcd3203fcf2dcb6cf29db7cf25ebad121bb6cf21fbbd11dd36cf1dfbed119db8cf1a03fd115e3ad311bb6d111fbbd30dd36d10dfbed509bb6d309db7d10a03fd505c36d305db7d10603fd501db7d301ebad4fddbad2fdfbbd4f9f3bd6f5bb6d4f5ebcd6f1bb6d6edcb6d6e9d37 : ℕ) >>> (7*n)) &&& 127; (List.range 62).flatMap (fun t => (List.range (d (4*t+1)-d (4*t))).map (fun i => w (i+d (4*t)) + w (d (4*t+2)) + w (d (4*t+3))))) ↔ (620756992 ≤ q ∧ q < 629145600 ∧ (fun a b q : ℕ => ∃ i j k : ℕ, a ≤ i ∧ i < b ∧ i < j ∧ j < k ∧ k < 132 ∧ w i + w j + w k = q) 54 64 q)

def H3 : Prop := let w := (fun i : ℕ => ((((List.range 764).filter (fun p => (0x220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a2880 : ℕ).testBit p)).map (fun p => p^4/240)).toArray)[i]?.getD 0); ∀ q : ℕ, q ∈ (let d := fun n : ℕ => ((0xbd720c0bb723c5bf6e0c0bd6e1c1bb6e4c7b96e5cabf6a2c4bd6a345bb6a5cab96a6ccb76a74dbf663c5bd66446bb6664bb7667cdb5668d0bf62549bd62549bb6274db7628cfb5629d2b362a53c35e0c0c15e2c4bf5e6ccbd5e6ccbb5e8cfb95e9d2b75ea53b55eb54b35ebd6c35a1c1c15a3c5bd5a74dbb5a951b95aa53b55ab55c356241c1563c6bf5674dbd567cdbb569d1b956a53b756ad4c3522c4c1524c7bf527cdbb529d2c54e0c0c34e446c14e549bf4e8cfbd4e8d0c54a241c34a548c14a64abf4a951bd4a951c7460c0c5462c4c346549c1466ccc7421c1c5423c5c34264ac73e241c53e3c6c33e64bc13e74dcb3a0c0c93a140c73a345c53a548cb360c0c9361c1c7363c5c536549cb322c2c932344c7324c7c53264acd2e0c0cb2e345c92e3c6c72e549cd2a1c1cb2a3c5c92a446cd262c3cb264c7c9264c8cd22345cd1e3c5cf1a0c0cf160c0cf12241cf0e1c2 : ℕ) >>> (7*n)) &&& 127; (List.range 97).flatMap (fun t => (List.range (d (4*t+1)-d (4*t))).map (fun i => w (i+d (4*t)) + w (d (4*t+2)) + w (d (4*t+3))))) ↔ (620756992 ≤ q ∧ q < 629145600 ∧ (fun a b q : ℕ => ∃ i j k : ℕ, a ≤ i ∧ i < b ∧ i < j ∧ j < k ∧ k < 132 ∧ w i + w j + w k = q) 64 132 q)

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

theorem main : H1 → H2 → H3 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H4 := by
  intro h1 h2 h3
  dsimp only [OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H4]
  dsimp only [H1] at h1
  dsimp only [H2] at h2
  dsimp only [H3] at h3
  let w := (fun i : ℕ => ((((List.range 764).filter (fun p => (0x220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a2880 : ℕ).testBit p)).map (fun p => p^4/240)).toArray)[i]?.getD 0)
  let out := (let d := fun n : ℕ => ((0xbf75e3abd75fbbbf7203fbd720bfbb723c5c16d8adbf6e0c0bd6e1c1bb6e4c7b96e5cac3698adc169d35bf6a2c4bd6a345bb6a5cab96a6ccb76a74dc365ab0c165e3abf663c5bd66446bb6664bb7667cdb5668d0c361dbac16203fbf62549bd62549bb6274db7628cfb5629d2b362a53c75d82dc55dd35c35e0bfc15e2c4bf5e6ccbd5e6ccbb5e8cfb95e9d2b75ea53b55eb54b35ebd6c759a2dc559dbac35a1c1c15a3c5bd5a74dbb5a951b95aa53b55ab55c755b31c555ebbc356241c1563c6bf5674dbd567cdbb569d1b956a53b756ad4c751d35c551fbcc3522c4c1524c7bf527cdbb529d2cb4d9adc94dbb2c74df3bc54e0c0c34e446c14e549bf4e8cfbd4e8d0cb49c33c949db7c74a03ec54a241c34a548c14a64abf4a951bd4a951cd4582dcb45db7c945e3ac7460bfc5462c4c346549c1466cccd41ab0cb41ebbc941fbcc7421c1c5423c5c34264acd3dbb2cb3dfbbc93dfbec73e241c53e3c6c33e64bc13e74dcd39dbacb3a0bfc93a140c73a345c53a548cd35e3acb360bfc9361c1c7363c5c536549cf319adcd3203fcb322c2c932344c7324c7c53264acf2dcb4cd2e0c0cb2e345c92e3c6c72e549cf29db7cd2a1c1cb2a3c5c92a446d125a2dcf25ebacd262c3cb264c7c9264c8d121bb2cf21fbbcd22345d11dd34cf1dfbecd1e3c5d3197add119db8cf1a0bfd3159add115e3acf160c0d51192dd311bb2d111fbbcf12241d50dab0d30dd34d10dfbecf0e1c2d509bb2d309db7d10a03fd505c33d305db7d10603fd501db7d301ebad6fd82dd4fddbad2fdfbbd6f9ab0d4f9f3bd6f5bb2d4f5ebcd6f1bb2d6edcb3d6e9d37d8e592dd8e192dd8dd92dd8d9a2dd8d5a2dd8d1a30d8cd9b2dac572ddac17addabd7addab972d : ℕ) >>> (7*n)) &&& 127; (List.range 181).flatMap (fun t => (List.range (d (4*t+1)-d (4*t))).map (fun i => w (i+d (4*t)) + w (d (4*t+2)) + w (d (4*t+3)))))
  let parts := (((let d := fun n : ℕ => ((0xc16d8adc3698adc169b35c365ab0c75d82dc55db35c759a2dc755b31c751b35cb4d9adc94db32cb49b33cd4582dcd41ab0cd3db32cf319adcf2db34d125a2dd121b32d11db34d3197add3159add51192dd311b32d50dab0d30db34d509b32d505b33d6fd82dd6f9ab0d6f5b32d6f1b32d6edb33d8e592dd8e192dd8dd92dd8d9a2dd8d5a2dd8d1a30d8cd9b2dac572ddac17addabd7addab972d : ℕ) >>> (7*n)) &&& 127; (List.range 44).flatMap (fun t => (List.range (d (4*t+1)-d (4*t))).map (fun i => w (i+d (4*t)) + w (d (4*t+2)) + w (d (4*t+3))))) ++ (let d := fun n : ℕ => ((0xbf75e3abd75fbbbf7203fbd7203fc169d36c165e3ac361dbac16203fc55dd36c35e03fc559dbac555ebbc751d36c551fbcc94dbb6c74df3bcb49c36c949db7c74a03ecb45db7c945e3ac74603fcb41ebbc941fbccd3dbb6cb3dfbbc93dfbecd39dbacb3a03fcd35e3acb3603fcd3203fcf2dcb6cf29db7cf25ebad121bb6cf21fbbd11dd36cf1dfbed119db8cf1a03fd115e3ad311bb6d111fbbd30dd36d10dfbed509bb6d309db7d10a03fd505c36d305db7d10603fd501db7d301ebad4fddbad2fdfbbd4f9f3bd6f5bb6d4f5ebcd6f1bb6d6edcb6d6e9d37 : ℕ) >>> (7*n)) &&& 127; (List.range 62).flatMap (fun t => (List.range (d (4*t+1)-d (4*t))).map (fun i => w (i+d (4*t)) + w (d (4*t+2)) + w (d (4*t+3)))))) ++ (let d := fun n : ℕ => ((0xbd720c0bb723c5bf6e0c0bd6e1c1bb6e4c7b96e5cabf6a2c4bd6a345bb6a5cab96a6ccb76a74dbf663c5bd66446bb6664bb7667cdb5668d0bf62549bd62549bb6274db7628cfb5629d2b362a53c35e0c0c15e2c4bf5e6ccbd5e6ccbb5e8cfb95e9d2b75ea53b55eb54b35ebd6c35a1c1c15a3c5bd5a74dbb5a951b95aa53b55ab55c356241c1563c6bf5674dbd567cdbb569d1b956a53b756ad4c3522c4c1524c7bf527cdbb529d2c54e0c0c34e446c14e549bf4e8cfbd4e8d0c54a241c34a548c14a64abf4a951bd4a951c7460c0c5462c4c346549c1466ccc7421c1c5423c5c34264ac73e241c53e3c6c33e64bc13e74dcb3a0c0c93a140c73a345c53a548cb360c0c9361c1c7363c5c536549cb322c2c932344c7324c7c53264acd2e0c0cb2e345c92e3c6c72e549cd2a1c1cb2a3c5c92a446cd262c3cb264c7c9264c8cd22345cd1e3c5cf1a0c0cf160c0cf12241cf0e1c2 : ℕ) >>> (7*n)) &&& 127; (List.range 97).flatMap (fun t => (List.range (d (4*t+1)-d (4*t))).map (fun i => w (i+d (4*t)) + w (d (4*t+2)) + w (d (4*t+3))))))
  have eqParts : adjacentUnique (radixOrder 30 parts) = adjacentUnique (radixOrder 30 out) := by decide +kernel
  have group_membership := aligned_mem parts out eqParts

  intro q
  change q ∈ out ↔ 620756992 ≤ q ∧ q < 629145600 ∧ _
  rw [group_membership q]
  simp only [parts,w,List.mem_append,h1 ,h2 ,h3]
  constructor
  · intro support
    rcases support with (s|s)|s <;>
      obtain ⟨l,r,i,j,k,lo,hi,ij,jk,kl,total⟩ := s <;>
      exact ⟨l,r,i,j,k,by omega,by omega,ij,jk,kl,total⟩
  · rintro ⟨l,r,i,j,k,lo,hi,ij,jk,kl,total⟩
    by_cases early : i < 54
    · exact Or.inl (Or.inl ⟨l,r,i,j,k,lo,early,ij,jk,kl,total⟩)
    · by_cases mid : i < 64
      · exact Or.inl (Or.inr ⟨l,r,i,j,k,by omega,mid,ij,jk,kl,total⟩)
      · exact Or.inr ⟨l,r,i,j,k,by omega,hi,ij,jk,kl,total⟩

end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1
