import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
open private forRank rankOneExpected rankTwoExpected in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1
open private clipped downIds upIds capWidth down up in forRank

private def rank1Input : List ℕ := clipped (down 69) downIds 1 0 capWidth
private def rank1Output : List ℕ := rankOneExpected
private def rank1Emit (d : ℕ) : List ℕ :=
  (clipped (up 69) upIds 1 (1015021568-864950318-d) (capWidth-d)).map (fun u => 864950318+d+u)

private def rank2Input : List ℕ := clipped (down 69) downIds 2 0 capWidth
private def rank2Output : List ℕ := rankTwoExpected
private def rank2Emit (d : ℕ) : List ℕ :=
  (clipped (up 69) upIds 2 (1015021568-864950318-d) (capWidth-d)).map (fun u => 864950318+d+u)

def H1 : Prop := rank1Input.flatMap rank1Emit = rank1Output
def H2 : Prop := rank2Input.flatMap rank2Emit = rank2Output

theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro first second
  exact ⟨first, second⟩
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
