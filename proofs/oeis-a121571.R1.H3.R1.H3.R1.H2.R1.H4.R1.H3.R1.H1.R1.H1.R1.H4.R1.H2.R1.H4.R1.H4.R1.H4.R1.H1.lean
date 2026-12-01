import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1
import Mathlib.Tactic
import Mathlib.Tactic.Eval
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.ModEq

open private merged in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1.H1
open private missingSum in SevenCount.Tally.add_slice

private theorem prefix0 : missingSum merged 0=0 := by
  simp [missingSum]

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem prefix1 : missingSum merged 4096=2146 := by
  exact SevenCount.Tally.extend (v:=merged) (start:=0) (len:=4096)
    (a:=0) (b:=2146) prefix0 (by decide +kernel) (by decide)

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem prefix2 : missingSum merged 8192=4279 := by
  exact SevenCount.Tally.extend (v:=merged) (start:=4096) (len:=4096)
    (a:=2146) (b:=2133) prefix1 (by decide +kernel) (by decide)

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem prefix3 : missingSum merged 12288=6388 := by
  exact SevenCount.Tally.extend (v:=merged) (start:=8192) (len:=4096)
    (a:=4279) (b:=2109) prefix2 (by decide +kernel) (by decide)

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem prefix4 : missingSum merged 16384=8511 := by
  exact SevenCount.Tally.extend (v:=merged) (start:=12288) (len:=4096)
    (a:=6388) (b:=2123) prefix3 (by decide +kernel) (by decide)

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem prefix5 : missingSum merged 20480=10574 := by
  exact SevenCount.Tally.extend (v:=merged) (start:=16384) (len:=4096)
    (a:=8511) (b:=2063) prefix4 (by decide +kernel) (by decide)

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem prefix6 : missingSum merged 24576=12669 := by
  exact SevenCount.Tally.extend (v:=merged) (start:=20480) (len:=4096)
    (a:=10574) (b:=2095) prefix5 (by decide +kernel) (by decide)

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem prefix7 : missingSum merged 28672=14730 := by
  exact SevenCount.Tally.extend (v:=merged) (start:=24576) (len:=4096)
    (a:=12669) (b:=2061) prefix6 (by decide +kernel) (by decide)

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem prefix8 : missingSum merged 32768=16830 := by
  exact SevenCount.Tally.extend (v:=merged) (start:=28672) (len:=4096)
    (a:=14730) (b:=2100) prefix7 (by decide +kernel) (by decide)

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem prefix9 : missingSum merged 36864=18916 := by
  exact SevenCount.Tally.extend (v:=merged) (start:=32768) (len:=4096)
    (a:=16830) (b:=2086) prefix8 (by decide +kernel) (by decide)

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem prefix10 : missingSum merged 40960=21024 := by
  exact SevenCount.Tally.extend (v:=merged) (start:=36864) (len:=4096)
    (a:=18916) (b:=2108) prefix9 (by decide +kernel) (by decide)

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem prefix11 : missingSum merged 45056=23124 := by
  exact SevenCount.Tally.extend (v:=merged) (start:=40960) (len:=4096)
    (a:=21024) (b:=2100) prefix10 (by decide +kernel) (by decide)

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem prefix12 : missingSum merged 49152=25285 := by
  exact SevenCount.Tally.extend (v:=merged) (start:=45056) (len:=4096)
    (a:=23124) (b:=2161) prefix11 (by decide +kernel) (by decide)

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem prefix13 : missingSum merged 53248=27415 := by
  exact SevenCount.Tally.extend (v:=merged) (start:=49152) (len:=4096)
    (a:=25285) (b:=2130) prefix12 (by decide +kernel) (by decide)

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem prefix14 : missingSum merged 57344=29553 := by
  exact SevenCount.Tally.extend (v:=merged) (start:=53248) (len:=4096)
    (a:=27415) (b:=2138) prefix13 (by decide +kernel) (by decide)

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem prefix15 : missingSum merged 61440=31614 := by
  exact SevenCount.Tally.extend (v:=merged) (start:=57344) (len:=4096)
    (a:=29553) (b:=2061) prefix14 (by decide +kernel) (by decide)

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem prefix16 : missingSum merged 65536=33698 := by
  exact SevenCount.Tally.extend (v:=merged) (start:=61440) (len:=4096)
    (a:=31614) (b:=2084) prefix15 (by decide +kernel) (by decide)

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1.H1 := by
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1.H1
  exact (SevenCount.Tally.pop_eq_sum merged 65536 (by decide)).trans prefix16
