import NoeFromExactCount
import H3TerminalCases.Complete

namespace NoeCertificate

/-- Both claims in T. D. Noe's fourth-power conjecture, with the exact project statement. -/
theorem complete : type_of% @OMA.S_oeis_a121571.main :=
  complete_of_count FourthVerifiedCount.exact

end NoeCertificate

example : ¬ OMA.S_oeis_a121571.Rep 340250525752 ∧
    (∀ m : ℕ, 340250525752 < m → OMA.S_oeis_a121571.Rep m) ∧
    {m : ℕ | 0 < m ∧ ¬ OMA.S_oeis_a121571.Rep m}.ncard = 31332338304 :=
  NoeCertificate.complete

#print axioms NoeCertificate.complete
