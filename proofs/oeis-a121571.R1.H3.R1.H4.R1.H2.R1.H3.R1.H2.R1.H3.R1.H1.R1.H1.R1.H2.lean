import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1
import Mathlib

namespace SparseNegativeNumeric

open Finset

private def w (i : ℕ) := i^4/240

private theorem wmon : Monotone w := by
  intro x y le
  exact Nat.div_le_div_right (Nat.pow_le_pow_left le 4)

private def check (q y b : ℕ) : Prop :=
  q < w y + 2 ∨ w y + w y + 2 < q ∨
    (w b + w y + 2 < q ∧ q < w (b+1) + w y + 2)

private instance (q y b : ℕ) : Decidable (check q y b) := by
  unfold check
  infer_instance

private theorem excludes {q x y b : ℕ} (xy : x ≤ y) (checked : check q y b) :
    w x + w y + 2 ≠ q := by
  intro eq
  rcases checked with small | big | ⟨below, above⟩
  · omega
  · have h := wmon xy
    omega
  by_cases edge : x ≤ b
  · have h := wmon edge
    omega
  · have h := wmon (show b+1 ≤ x by omega)
    omega

private def q0Cuts : Array ℕ := #[359, 358, 357, 356, 354, 353, 352, 351, 350, 349, 348, 346, 345, 344, 343, 341, 340, 339, 337, 336, 334, 333, 331, 330, 328, 326, 325, 323, 321, 320, 318, 316, 314, 312, 310, 308, 306, 303, 301, 299, 296, 294, 291, 289, 286, 283, 280, 277, 274, 270, 267, 263, 259, 255, 250, 246, 241, 235, 230, 223, 216, 209, 200, 190, 177, 162, 140, 92]

private def q0Low : 2*w (361-1)+2 < 140121294 := by decide +kernel
private def q0High : 140121294 < w 429+2 := by decide +kernel

set_option maxRecDepth 10000 in
private def q0Check0 : ∀ i ∈ range 12,
    check 140121294 (361+(0+i)) (q0Cuts[0+i]?.getD 0) := by decide +kernel

set_option maxRecDepth 10000 in
private def q0Check12 : ∀ i ∈ range 12,
    check 140121294 (361+(12+i)) (q0Cuts[12+i]?.getD 0) := by decide +kernel

set_option maxRecDepth 10000 in
private def q0Check24 : ∀ i ∈ range 12,
    check 140121294 (361+(24+i)) (q0Cuts[24+i]?.getD 0) := by decide +kernel

set_option maxRecDepth 10000 in
private def q0Check36 : ∀ i ∈ range 12,
    check 140121294 (361+(36+i)) (q0Cuts[36+i]?.getD 0) := by decide +kernel

set_option maxRecDepth 10000 in
private def q0Check48 : ∀ i ∈ range 12,
    check 140121294 (361+(48+i)) (q0Cuts[48+i]?.getD 0) := by decide +kernel

set_option maxRecDepth 10000 in
private def q0Check60 : ∀ i ∈ range 8,
    check 140121294 (361+(60+i)) (q0Cuts[60+i]?.getD 0) := by decide +kernel

private theorem q0 (x y : ℕ) (order : x ≤ y) (_hy : y < 490) :
    w x + w y + 2 ≠ 140121294 := by
  by_cases low : y < 361
  · have hy := wmon (show y ≤ 361-1 by omega)
    have hx := wmon order
    have cap := q0Low
    omega
  by_cases high : 429 ≤ y
  · have hy := wmon high
    have cap := q0High
    omega
  by_cases t0 : y < 373
  ·
    have cert := q0Check0 (y-361) (mem_range.mpr (by omega))
    rw [show 361+(0+(y-361)) = y by omega] at cert
    exact excludes order cert
  by_cases t12 : y < 385
  ·
    have cert := q0Check12 (y-373) (mem_range.mpr (by omega))
    rw [show 361+(12+(y-373)) = y by omega] at cert
    exact excludes order cert
  by_cases t24 : y < 397
  ·
    have cert := q0Check24 (y-385) (mem_range.mpr (by omega))
    rw [show 361+(24+(y-385)) = y by omega] at cert
    exact excludes order cert
  by_cases t36 : y < 409
  ·
    have cert := q0Check36 (y-397) (mem_range.mpr (by omega))
    rw [show 361+(36+(y-397)) = y by omega] at cert
    exact excludes order cert
  by_cases t48 : y < 421
  ·
    have cert := q0Check48 (y-409) (mem_range.mpr (by omega))
    rw [show 361+(48+(y-409)) = y by omega] at cert
    exact excludes order cert
  have cert := q0Check60 (y-421) (mem_range.mpr (by omega))
  rw [show 361+(60+(y-421)) = y by omega] at cert
  exact excludes order cert

private def q1Cuts : Array ℕ := #[361, 360, 359, 358, 357, 356, 355, 353, 352, 351, 350, 349, 347, 346, 345, 344, 342, 341, 340, 338, 337, 335, 334, 332, 331, 329, 327, 326, 324, 322, 320, 319, 317, 315, 313, 311, 309, 306, 304, 302, 300, 297, 295, 292, 289, 287, 284, 281, 277, 274, 271, 267, 263, 259, 255, 251, 246, 241, 236, 230, 223, 216, 208, 199, 189, 176, 160, 137, 77]

private def q1Low : 2*w (362-1)+2 < 142603475 := by decide +kernel
private def q1High : 142603475 < w 431+2 := by decide +kernel

set_option maxRecDepth 10000 in
private def q1Check0 : ∀ i ∈ range 12,
    check 142603475 (362+(0+i)) (q1Cuts[0+i]?.getD 0) := by decide +kernel

set_option maxRecDepth 10000 in
private def q1Check12 : ∀ i ∈ range 12,
    check 142603475 (362+(12+i)) (q1Cuts[12+i]?.getD 0) := by decide +kernel

set_option maxRecDepth 10000 in
private def q1Check24 : ∀ i ∈ range 12,
    check 142603475 (362+(24+i)) (q1Cuts[24+i]?.getD 0) := by decide +kernel

set_option maxRecDepth 10000 in
private def q1Check36 : ∀ i ∈ range 12,
    check 142603475 (362+(36+i)) (q1Cuts[36+i]?.getD 0) := by decide +kernel

set_option maxRecDepth 10000 in
private def q1Check48 : ∀ i ∈ range 12,
    check 142603475 (362+(48+i)) (q1Cuts[48+i]?.getD 0) := by decide +kernel

set_option maxRecDepth 10000 in
private def q1Check60 : ∀ i ∈ range 9,
    check 142603475 (362+(60+i)) (q1Cuts[60+i]?.getD 0) := by decide +kernel

private theorem q1 (x y : ℕ) (order : x ≤ y) (_hy : y < 490) :
    w x + w y + 2 ≠ 142603475 := by
  by_cases low : y < 362
  · have hy := wmon (show y ≤ 362-1 by omega)
    have hx := wmon order
    have cap := q1Low
    omega
  by_cases high : 431 ≤ y
  · have hy := wmon high
    have cap := q1High
    omega
  by_cases t0 : y < 374
  ·
    have cert := q1Check0 (y-362) (mem_range.mpr (by omega))
    rw [show 362+(0+(y-362)) = y by omega] at cert
    exact excludes order cert
  by_cases t12 : y < 386
  ·
    have cert := q1Check12 (y-374) (mem_range.mpr (by omega))
    rw [show 362+(12+(y-374)) = y by omega] at cert
    exact excludes order cert
  by_cases t24 : y < 398
  ·
    have cert := q1Check24 (y-386) (mem_range.mpr (by omega))
    rw [show 362+(24+(y-386)) = y by omega] at cert
    exact excludes order cert
  by_cases t36 : y < 410
  ·
    have cert := q1Check36 (y-398) (mem_range.mpr (by omega))
    rw [show 362+(36+(y-398)) = y by omega] at cert
    exact excludes order cert
  by_cases t48 : y < 422
  ·
    have cert := q1Check48 (y-410) (mem_range.mpr (by omega))
    rw [show 362+(48+(y-410)) = y by omega] at cert
    exact excludes order cert
  have cert := q1Check60 (y-422) (mem_range.mpr (by omega))
  rw [show 362+(60+(y-422)) = y by omega] at cert
  exact excludes order cert

private def q2Cuts : Array ℕ := #[361, 360, 359, 358, 357, 356, 355, 354, 353, 352, 351, 349, 348, 347, 346, 344, 343, 342, 340, 339, 337, 336, 334, 333, 331, 330, 328, 327, 325, 323, 321, 319, 318, 316, 314, 312, 310, 307, 305, 303, 301, 298, 296, 293, 290, 288, 285, 282, 279, 275, 272, 269, 265, 261, 257, 253, 248, 243, 238, 232, 226, 219, 211, 203, 193, 181, 167, 146, 110]

private def q2Low : 2*w (362-1)+2 < 143064283 := by decide +kernel
private def q2High : 143064283 < w 431+2 := by decide +kernel

set_option maxRecDepth 10000 in
private def q2Check0 : ∀ i ∈ range 12,
    check 143064283 (362+(0+i)) (q2Cuts[0+i]?.getD 0) := by decide +kernel

set_option maxRecDepth 10000 in
private def q2Check12 : ∀ i ∈ range 12,
    check 143064283 (362+(12+i)) (q2Cuts[12+i]?.getD 0) := by decide +kernel

set_option maxRecDepth 10000 in
private def q2Check24 : ∀ i ∈ range 12,
    check 143064283 (362+(24+i)) (q2Cuts[24+i]?.getD 0) := by decide +kernel

set_option maxRecDepth 10000 in
private def q2Check36 : ∀ i ∈ range 12,
    check 143064283 (362+(36+i)) (q2Cuts[36+i]?.getD 0) := by decide +kernel

set_option maxRecDepth 10000 in
private def q2Check48 : ∀ i ∈ range 12,
    check 143064283 (362+(48+i)) (q2Cuts[48+i]?.getD 0) := by decide +kernel

set_option maxRecDepth 10000 in
private def q2Check60 : ∀ i ∈ range 9,
    check 143064283 (362+(60+i)) (q2Cuts[60+i]?.getD 0) := by decide +kernel

private theorem q2 (x y : ℕ) (order : x ≤ y) (_hy : y < 490) :
    w x + w y + 2 ≠ 143064283 := by
  by_cases low : y < 362
  · have hy := wmon (show y ≤ 362-1 by omega)
    have hx := wmon order
    have cap := q2Low
    omega
  by_cases high : 431 ≤ y
  · have hy := wmon high
    have cap := q2High
    omega
  by_cases t0 : y < 374
  ·
    have cert := q2Check0 (y-362) (mem_range.mpr (by omega))
    rw [show 362+(0+(y-362)) = y by omega] at cert
    exact excludes order cert
  by_cases t12 : y < 386
  ·
    have cert := q2Check12 (y-374) (mem_range.mpr (by omega))
    rw [show 362+(12+(y-374)) = y by omega] at cert
    exact excludes order cert
  by_cases t24 : y < 398
  ·
    have cert := q2Check24 (y-386) (mem_range.mpr (by omega))
    rw [show 362+(24+(y-386)) = y by omega] at cert
    exact excludes order cert
  by_cases t36 : y < 410
  ·
    have cert := q2Check36 (y-398) (mem_range.mpr (by omega))
    rw [show 362+(36+(y-398)) = y by omega] at cert
    exact excludes order cert
  by_cases t48 : y < 422
  ·
    have cert := q2Check48 (y-410) (mem_range.mpr (by omega))
    rw [show 362+(48+(y-410)) = y by omega] at cert
    exact excludes order cert
  have cert := q2Check60 (y-422) (mem_range.mpr (by omega))
  rw [show 362+(60+(y-422)) = y by omega] at cert
  exact excludes order cert

private def q3Cuts : Array ℕ := #[362, 361, 360, 359, 358, 357, 356, 354, 353, 352, 351, 350, 349, 347, 346, 345, 343, 342, 341, 339, 338, 336, 335, 333, 332, 330, 329, 327, 325, 323, 322, 320, 318, 316, 314, 312, 310, 308, 305, 303, 301, 298, 296, 293, 291, 288, 285, 282, 279, 276, 272, 269, 265, 261, 257, 252, 248, 243, 237, 232, 225, 218, 211, 202, 192, 180, 165, 144, 102]

private def q3Low : 2*w (363-1)+2 < 144242410 := by decide +kernel
private def q3High : 144242410 < w 432+2 := by decide +kernel

set_option maxRecDepth 10000 in
private def q3Check0 : ∀ i ∈ range 12,
    check 144242410 (363+(0+i)) (q3Cuts[0+i]?.getD 0) := by decide +kernel

set_option maxRecDepth 10000 in
private def q3Check12 : ∀ i ∈ range 12,
    check 144242410 (363+(12+i)) (q3Cuts[12+i]?.getD 0) := by decide +kernel

set_option maxRecDepth 10000 in
private def q3Check24 : ∀ i ∈ range 12,
    check 144242410 (363+(24+i)) (q3Cuts[24+i]?.getD 0) := by decide +kernel

set_option maxRecDepth 10000 in
private def q3Check36 : ∀ i ∈ range 12,
    check 144242410 (363+(36+i)) (q3Cuts[36+i]?.getD 0) := by decide +kernel

set_option maxRecDepth 10000 in
private def q3Check48 : ∀ i ∈ range 12,
    check 144242410 (363+(48+i)) (q3Cuts[48+i]?.getD 0) := by decide +kernel

set_option maxRecDepth 10000 in
private def q3Check60 : ∀ i ∈ range 9,
    check 144242410 (363+(60+i)) (q3Cuts[60+i]?.getD 0) := by decide +kernel

private theorem q3 (x y : ℕ) (order : x ≤ y) (_hy : y < 490) :
    w x + w y + 2 ≠ 144242410 := by
  by_cases low : y < 363
  · have hy := wmon (show y ≤ 363-1 by omega)
    have hx := wmon order
    have cap := q3Low
    omega
  by_cases high : 432 ≤ y
  · have hy := wmon high
    have cap := q3High
    omega
  by_cases t0 : y < 375
  ·
    have cert := q3Check0 (y-363) (mem_range.mpr (by omega))
    rw [show 363+(0+(y-363)) = y by omega] at cert
    exact excludes order cert
  by_cases t12 : y < 387
  ·
    have cert := q3Check12 (y-375) (mem_range.mpr (by omega))
    rw [show 363+(12+(y-375)) = y by omega] at cert
    exact excludes order cert
  by_cases t24 : y < 399
  ·
    have cert := q3Check24 (y-387) (mem_range.mpr (by omega))
    rw [show 363+(24+(y-387)) = y by omega] at cert
    exact excludes order cert
  by_cases t36 : y < 411
  ·
    have cert := q3Check36 (y-399) (mem_range.mpr (by omega))
    rw [show 363+(36+(y-399)) = y by omega] at cert
    exact excludes order cert
  by_cases t48 : y < 423
  ·
    have cert := q3Check48 (y-411) (mem_range.mpr (by omega))
    rw [show 363+(48+(y-411)) = y by omega] at cert
    exact excludes order cert
  have cert := q3Check60 (y-423) (mem_range.mpr (by omega))
  rw [show 363+(60+(y-423)) = y by omega] at cert
  exact excludes order cert

private def q4Cuts : Array ℕ := #[362, 361, 360, 359, 358, 357, 356, 355, 354, 352, 351, 350, 349, 347, 346, 345, 344, 342, 341, 339, 338, 337, 335, 334, 332, 330, 329, 327, 325, 324, 322, 320, 318, 316, 314, 312, 310, 308, 306, 303, 301, 299, 296, 294, 291, 288, 285, 282, 279, 276, 273, 269, 265, 261, 257, 253, 248, 243, 238, 232, 226, 219, 212, 203, 193, 181, 167, 146, 109]

private def q4Low : 2*w (363-1)+2 < 144378921 := by decide +kernel
private def q4High : 144378921 < w 432+2 := by decide +kernel

set_option maxRecDepth 10000 in
private def q4Check0 : ∀ i ∈ range 12,
    check 144378921 (363+(0+i)) (q4Cuts[0+i]?.getD 0) := by decide +kernel

set_option maxRecDepth 10000 in
private def q4Check12 : ∀ i ∈ range 12,
    check 144378921 (363+(12+i)) (q4Cuts[12+i]?.getD 0) := by decide +kernel

set_option maxRecDepth 10000 in
private def q4Check24 : ∀ i ∈ range 12,
    check 144378921 (363+(24+i)) (q4Cuts[24+i]?.getD 0) := by decide +kernel

set_option maxRecDepth 10000 in
private def q4Check36 : ∀ i ∈ range 12,
    check 144378921 (363+(36+i)) (q4Cuts[36+i]?.getD 0) := by decide +kernel

set_option maxRecDepth 10000 in
private def q4Check48 : ∀ i ∈ range 12,
    check 144378921 (363+(48+i)) (q4Cuts[48+i]?.getD 0) := by decide +kernel

set_option maxRecDepth 10000 in
private def q4Check60 : ∀ i ∈ range 9,
    check 144378921 (363+(60+i)) (q4Cuts[60+i]?.getD 0) := by decide +kernel

private theorem q4 (x y : ℕ) (order : x ≤ y) (_hy : y < 490) :
    w x + w y + 2 ≠ 144378921 := by
  by_cases low : y < 363
  · have hy := wmon (show y ≤ 363-1 by omega)
    have hx := wmon order
    have cap := q4Low
    omega
  by_cases high : 432 ≤ y
  · have hy := wmon high
    have cap := q4High
    omega
  by_cases t0 : y < 375
  ·
    have cert := q4Check0 (y-363) (mem_range.mpr (by omega))
    rw [show 363+(0+(y-363)) = y by omega] at cert
    exact excludes order cert
  by_cases t12 : y < 387
  ·
    have cert := q4Check12 (y-375) (mem_range.mpr (by omega))
    rw [show 363+(12+(y-375)) = y by omega] at cert
    exact excludes order cert
  by_cases t24 : y < 399
  ·
    have cert := q4Check24 (y-387) (mem_range.mpr (by omega))
    rw [show 363+(24+(y-387)) = y by omega] at cert
    exact excludes order cert
  by_cases t36 : y < 411
  ·
    have cert := q4Check36 (y-399) (mem_range.mpr (by omega))
    rw [show 363+(36+(y-399)) = y by omega] at cert
    exact excludes order cert
  by_cases t48 : y < 423
  ·
    have cert := q4Check48 (y-411) (mem_range.mpr (by omega))
    rw [show 363+(48+(y-411)) = y by omega] at cert
    exact excludes order cert
  have cert := q4Check60 (y-423) (mem_range.mpr (by omega))
  rw [show 363+(60+(y-423)) = y by omega] at cert
  exact excludes order cert

private def q5Cuts : Array ℕ := #[362, 360, 359, 358, 357, 356, 355, 354, 353, 352, 350, 349, 348, 347, 345, 344, 343, 341, 340, 339, 337, 336, 334, 333, 331, 329, 328, 326, 324, 322, 321, 319, 317, 315, 313, 311, 309, 306, 304, 302, 299, 297, 294, 292, 289, 286, 283, 280, 277, 273, 270, 266, 262, 258, 254, 250, 245, 239, 234, 228, 221, 214, 205, 196, 185, 171, 152, 122]

private def q5Low : 2*w (364-1)+2 < 144703218 := by decide +kernel
private def q5High : 144703218 < w 432+2 := by decide +kernel

set_option maxRecDepth 10000 in
private def q5Check0 : ∀ i ∈ range 12,
    check 144703218 (364+(0+i)) (q5Cuts[0+i]?.getD 0) := by decide +kernel

set_option maxRecDepth 10000 in
private def q5Check12 : ∀ i ∈ range 12,
    check 144703218 (364+(12+i)) (q5Cuts[12+i]?.getD 0) := by decide +kernel

set_option maxRecDepth 10000 in
private def q5Check24 : ∀ i ∈ range 12,
    check 144703218 (364+(24+i)) (q5Cuts[24+i]?.getD 0) := by decide +kernel

set_option maxRecDepth 10000 in
private def q5Check36 : ∀ i ∈ range 12,
    check 144703218 (364+(36+i)) (q5Cuts[36+i]?.getD 0) := by decide +kernel

set_option maxRecDepth 10000 in
private def q5Check48 : ∀ i ∈ range 12,
    check 144703218 (364+(48+i)) (q5Cuts[48+i]?.getD 0) := by decide +kernel

set_option maxRecDepth 10000 in
private def q5Check60 : ∀ i ∈ range 8,
    check 144703218 (364+(60+i)) (q5Cuts[60+i]?.getD 0) := by decide +kernel

private theorem q5 (x y : ℕ) (order : x ≤ y) (_hy : y < 490) :
    w x + w y + 2 ≠ 144703218 := by
  by_cases low : y < 364
  · have hy := wmon (show y ≤ 364-1 by omega)
    have hx := wmon order
    have cap := q5Low
    omega
  by_cases high : 432 ≤ y
  · have hy := wmon high
    have cap := q5High
    omega
  by_cases t0 : y < 376
  ·
    have cert := q5Check0 (y-364) (mem_range.mpr (by omega))
    rw [show 364+(0+(y-364)) = y by omega] at cert
    exact excludes order cert
  by_cases t12 : y < 388
  ·
    have cert := q5Check12 (y-376) (mem_range.mpr (by omega))
    rw [show 364+(12+(y-376)) = y by omega] at cert
    exact excludes order cert
  by_cases t24 : y < 400
  ·
    have cert := q5Check24 (y-388) (mem_range.mpr (by omega))
    rw [show 364+(24+(y-388)) = y by omega] at cert
    exact excludes order cert
  by_cases t36 : y < 412
  ·
    have cert := q5Check36 (y-400) (mem_range.mpr (by omega))
    rw [show 364+(36+(y-400)) = y by omega] at cert
    exact excludes order cert
  by_cases t48 : y < 424
  ·
    have cert := q5Check48 (y-412) (mem_range.mpr (by omega))
    rw [show 364+(48+(y-412)) = y by omega] at cert
    exact excludes order cert
  have cert := q5Check60 (y-424) (mem_range.mpr (by omega))
  rw [show 364+(60+(y-424)) = y by omega] at cert
  exact excludes order cert

private def q6Cuts : Array ℕ := #[362, 361, 360, 359, 358, 357, 356, 355, 353, 352, 351, 350, 349, 347, 346, 345, 343, 342, 341, 339, 338, 336, 335, 333, 332, 330, 328, 327, 325, 323, 321, 320, 318, 316, 314, 312, 310, 307, 305, 303, 301, 298, 296, 293, 290, 287, 284, 281, 278, 275, 271, 268, 264, 260, 256, 251, 247, 242, 236, 230, 224, 217, 209, 200, 189, 176, 160, 135, 66]

private def q6Low : 2*w (364-1)+2 < 145200742 := by decide +kernel
private def q6High : 145200742 < w 433+2 := by decide +kernel

set_option maxRecDepth 10000 in
private def q6Check0 : ∀ i ∈ range 12,
    check 145200742 (364+(0+i)) (q6Cuts[0+i]?.getD 0) := by decide +kernel

set_option maxRecDepth 10000 in
private def q6Check12 : ∀ i ∈ range 12,
    check 145200742 (364+(12+i)) (q6Cuts[12+i]?.getD 0) := by decide +kernel

set_option maxRecDepth 10000 in
private def q6Check24 : ∀ i ∈ range 12,
    check 145200742 (364+(24+i)) (q6Cuts[24+i]?.getD 0) := by decide +kernel

set_option maxRecDepth 10000 in
private def q6Check36 : ∀ i ∈ range 12,
    check 145200742 (364+(36+i)) (q6Cuts[36+i]?.getD 0) := by decide +kernel

set_option maxRecDepth 10000 in
private def q6Check48 : ∀ i ∈ range 12,
    check 145200742 (364+(48+i)) (q6Cuts[48+i]?.getD 0) := by decide +kernel

set_option maxRecDepth 10000 in
private def q6Check60 : ∀ i ∈ range 9,
    check 145200742 (364+(60+i)) (q6Cuts[60+i]?.getD 0) := by decide +kernel

private theorem q6 (x y : ℕ) (order : x ≤ y) (_hy : y < 490) :
    w x + w y + 2 ≠ 145200742 := by
  by_cases low : y < 364
  · have hy := wmon (show y ≤ 364-1 by omega)
    have hx := wmon order
    have cap := q6Low
    omega
  by_cases high : 433 ≤ y
  · have hy := wmon high
    have cap := q6High
    omega
  by_cases t0 : y < 376
  ·
    have cert := q6Check0 (y-364) (mem_range.mpr (by omega))
    rw [show 364+(0+(y-364)) = y by omega] at cert
    exact excludes order cert
  by_cases t12 : y < 388
  ·
    have cert := q6Check12 (y-376) (mem_range.mpr (by omega))
    rw [show 364+(12+(y-376)) = y by omega] at cert
    exact excludes order cert
  by_cases t24 : y < 400
  ·
    have cert := q6Check24 (y-388) (mem_range.mpr (by omega))
    rw [show 364+(24+(y-388)) = y by omega] at cert
    exact excludes order cert
  by_cases t36 : y < 412
  ·
    have cert := q6Check36 (y-400) (mem_range.mpr (by omega))
    rw [show 364+(36+(y-400)) = y by omega] at cert
    exact excludes order cert
  by_cases t48 : y < 424
  ·
    have cert := q6Check48 (y-412) (mem_range.mpr (by omega))
    rw [show 364+(48+(y-412)) = y by omega] at cert
    exact excludes order cert
  have cert := q6Check60 (y-424) (mem_range.mpr (by omega))
  rw [show 364+(60+(y-424)) = y by omega] at cert
  exact excludes order cert

private def q7Cuts : Array ℕ := #[363, 362, 361, 360, 358, 357, 356, 355, 354, 353, 352, 350, 349, 348, 347, 345, 344, 343, 341, 340, 338, 337, 335, 334, 332, 331, 329, 327, 326, 324, 322, 320, 318, 317, 315, 313, 310, 308, 306, 304, 301, 299, 296, 294, 291, 288, 285, 282, 279, 276, 273, 269, 265, 261, 257, 253, 248, 243, 238, 232, 226, 219, 211, 203, 192, 180, 165, 144, 103]

private def q7Low : 2*w (364-1)+2 < 145595828 := by decide +kernel
private def q7High : 145595828 < w 433+2 := by decide +kernel

set_option maxRecDepth 10000 in
private def q7Check0 : ∀ i ∈ range 12,
    check 145595828 (364+(0+i)) (q7Cuts[0+i]?.getD 0) := by decide +kernel

set_option maxRecDepth 10000 in
private def q7Check12 : ∀ i ∈ range 12,
    check 145595828 (364+(12+i)) (q7Cuts[12+i]?.getD 0) := by decide +kernel

set_option maxRecDepth 10000 in
private def q7Check24 : ∀ i ∈ range 12,
    check 145595828 (364+(24+i)) (q7Cuts[24+i]?.getD 0) := by decide +kernel

set_option maxRecDepth 10000 in
private def q7Check36 : ∀ i ∈ range 12,
    check 145595828 (364+(36+i)) (q7Cuts[36+i]?.getD 0) := by decide +kernel

set_option maxRecDepth 10000 in
private def q7Check48 : ∀ i ∈ range 12,
    check 145595828 (364+(48+i)) (q7Cuts[48+i]?.getD 0) := by decide +kernel

set_option maxRecDepth 10000 in
private def q7Check60 : ∀ i ∈ range 9,
    check 145595828 (364+(60+i)) (q7Cuts[60+i]?.getD 0) := by decide +kernel

private theorem q7 (x y : ℕ) (order : x ≤ y) (_hy : y < 490) :
    w x + w y + 2 ≠ 145595828 := by
  by_cases low : y < 364
  · have hy := wmon (show y ≤ 364-1 by omega)
    have hx := wmon order
    have cap := q7Low
    omega
  by_cases high : 433 ≤ y
  · have hy := wmon high
    have cap := q7High
    omega
  by_cases t0 : y < 376
  ·
    have cert := q7Check0 (y-364) (mem_range.mpr (by omega))
    rw [show 364+(0+(y-364)) = y by omega] at cert
    exact excludes order cert
  by_cases t12 : y < 388
  ·
    have cert := q7Check12 (y-376) (mem_range.mpr (by omega))
    rw [show 364+(12+(y-376)) = y by omega] at cert
    exact excludes order cert
  by_cases t24 : y < 400
  ·
    have cert := q7Check24 (y-388) (mem_range.mpr (by omega))
    rw [show 364+(24+(y-388)) = y by omega] at cert
    exact excludes order cert
  by_cases t36 : y < 412
  ·
    have cert := q7Check36 (y-400) (mem_range.mpr (by omega))
    rw [show 364+(36+(y-400)) = y by omega] at cert
    exact excludes order cert
  by_cases t48 : y < 424
  ·
    have cert := q7Check48 (y-412) (mem_range.mpr (by omega))
    rw [show 364+(48+(y-412)) = y by omega] at cert
    exact excludes order cert
  have cert := q7Check60 (y-424) (mem_range.mpr (by omega))
  rw [show 364+(60+(y-424)) = y by omega] at cert
  exact excludes order cert

private def q8Cuts : Array ℕ := #[363, 362, 361, 360, 359, 358, 357, 356, 355, 353, 352, 351, 350, 349, 347, 346, 345, 343, 342, 341, 339, 338, 336, 335, 333, 331, 330, 328, 326, 325, 323, 321, 319, 317, 315, 313, 311, 309, 307, 305, 302, 300, 297, 295, 292, 289, 286, 284, 280, 277, 274, 270, 267, 263, 259, 254, 250, 245, 240, 234, 228, 221, 214, 205, 196, 184, 170, 151, 120]

private def q8Low : 2*w (364-1)+2 < 146000244 := by decide +kernel
private def q8High : 146000244 < w 433+2 := by decide +kernel

set_option maxRecDepth 10000 in
private def q8Check0 : ∀ i ∈ range 12,
    check 146000244 (364+(0+i)) (q8Cuts[0+i]?.getD 0) := by decide +kernel

set_option maxRecDepth 10000 in
private def q8Check12 : ∀ i ∈ range 12,
    check 146000244 (364+(12+i)) (q8Cuts[12+i]?.getD 0) := by decide +kernel

set_option maxRecDepth 10000 in
private def q8Check24 : ∀ i ∈ range 12,
    check 146000244 (364+(24+i)) (q8Cuts[24+i]?.getD 0) := by decide +kernel

set_option maxRecDepth 10000 in
private def q8Check36 : ∀ i ∈ range 12,
    check 146000244 (364+(36+i)) (q8Cuts[36+i]?.getD 0) := by decide +kernel

set_option maxRecDepth 10000 in
private def q8Check48 : ∀ i ∈ range 12,
    check 146000244 (364+(48+i)) (q8Cuts[48+i]?.getD 0) := by decide +kernel

set_option maxRecDepth 10000 in
private def q8Check60 : ∀ i ∈ range 9,
    check 146000244 (364+(60+i)) (q8Cuts[60+i]?.getD 0) := by decide +kernel

private theorem q8 (x y : ℕ) (order : x ≤ y) (_hy : y < 490) :
    w x + w y + 2 ≠ 146000244 := by
  by_cases low : y < 364
  · have hy := wmon (show y ≤ 364-1 by omega)
    have hx := wmon order
    have cap := q8Low
    omega
  by_cases high : 433 ≤ y
  · have hy := wmon high
    have cap := q8High
    omega
  by_cases t0 : y < 376
  ·
    have cert := q8Check0 (y-364) (mem_range.mpr (by omega))
    rw [show 364+(0+(y-364)) = y by omega] at cert
    exact excludes order cert
  by_cases t12 : y < 388
  ·
    have cert := q8Check12 (y-376) (mem_range.mpr (by omega))
    rw [show 364+(12+(y-376)) = y by omega] at cert
    exact excludes order cert
  by_cases t24 : y < 400
  ·
    have cert := q8Check24 (y-388) (mem_range.mpr (by omega))
    rw [show 364+(24+(y-388)) = y by omega] at cert
    exact excludes order cert
  by_cases t36 : y < 412
  ·
    have cert := q8Check36 (y-400) (mem_range.mpr (by omega))
    rw [show 364+(36+(y-400)) = y by omega] at cert
    exact excludes order cert
  by_cases t48 : y < 424
  ·
    have cert := q8Check48 (y-412) (mem_range.mpr (by omega))
    rw [show 364+(48+(y-412)) = y by omega] at cert
    exact excludes order cert
  have cert := q8Check60 (y-424) (mem_range.mpr (by omega))
  rw [show 364+(60+(y-424)) = y by omega] at cert
  exact excludes order cert

private def q9Cuts : Array ℕ := #[363, 362, 361, 360, 359, 358, 357, 356, 355, 353, 352, 351, 350, 349, 347, 346, 345, 343, 342, 341, 339, 338, 336, 335, 333, 331, 330, 328, 326, 325, 323, 321, 319, 317, 315, 313, 311, 309, 307, 305, 302, 300, 297, 295, 292, 289, 287, 284, 280, 277, 274, 270, 267, 263, 259, 254, 250, 245, 240, 234, 228, 221, 214, 205, 196, 185, 171, 152, 121]

private def q9Low : 2*w (364-1)+2 < 146017856 := by decide +kernel
private def q9High : 146017856 < w 433+2 := by decide +kernel

set_option maxRecDepth 10000 in
private def q9Check0 : ∀ i ∈ range 12,
    check 146017856 (364+(0+i)) (q9Cuts[0+i]?.getD 0) := by decide +kernel

set_option maxRecDepth 10000 in
private def q9Check12 : ∀ i ∈ range 12,
    check 146017856 (364+(12+i)) (q9Cuts[12+i]?.getD 0) := by decide +kernel

set_option maxRecDepth 10000 in
private def q9Check24 : ∀ i ∈ range 12,
    check 146017856 (364+(24+i)) (q9Cuts[24+i]?.getD 0) := by decide +kernel

set_option maxRecDepth 10000 in
private def q9Check36 : ∀ i ∈ range 12,
    check 146017856 (364+(36+i)) (q9Cuts[36+i]?.getD 0) := by decide +kernel

set_option maxRecDepth 10000 in
private def q9Check48 : ∀ i ∈ range 12,
    check 146017856 (364+(48+i)) (q9Cuts[48+i]?.getD 0) := by decide +kernel

set_option maxRecDepth 10000 in
private def q9Check60 : ∀ i ∈ range 9,
    check 146017856 (364+(60+i)) (q9Cuts[60+i]?.getD 0) := by decide +kernel

private theorem q9 (x y : ℕ) (order : x ≤ y) (_hy : y < 490) :
    w x + w y + 2 ≠ 146017856 := by
  by_cases low : y < 364
  · have hy := wmon (show y ≤ 364-1 by omega)
    have hx := wmon order
    have cap := q9Low
    omega
  by_cases high : 433 ≤ y
  · have hy := wmon high
    have cap := q9High
    omega
  by_cases t0 : y < 376
  ·
    have cert := q9Check0 (y-364) (mem_range.mpr (by omega))
    rw [show 364+(0+(y-364)) = y by omega] at cert
    exact excludes order cert
  by_cases t12 : y < 388
  ·
    have cert := q9Check12 (y-376) (mem_range.mpr (by omega))
    rw [show 364+(12+(y-376)) = y by omega] at cert
    exact excludes order cert
  by_cases t24 : y < 400
  ·
    have cert := q9Check24 (y-388) (mem_range.mpr (by omega))
    rw [show 364+(24+(y-388)) = y by omega] at cert
    exact excludes order cert
  by_cases t36 : y < 412
  ·
    have cert := q9Check36 (y-400) (mem_range.mpr (by omega))
    rw [show 364+(36+(y-400)) = y by omega] at cert
    exact excludes order cert
  by_cases t48 : y < 424
  ·
    have cert := q9Check48 (y-412) (mem_range.mpr (by omega))
    rw [show 364+(48+(y-412)) = y by omega] at cert
    exact excludes order cert
  have cert := q9Check60 (y-424) (mem_range.mpr (by omega))
  rw [show 364+(60+(y-424)) = y by omega] at cert
  exact excludes order cert

private def q10Cuts : Array ℕ := #[363, 362, 361, 359, 358, 357, 356, 355, 354, 353, 351, 350, 349, 348, 346, 345, 344, 342, 341, 340, 338, 337, 335, 334, 332, 330, 329, 327, 325, 324, 322, 320, 318, 316, 314, 312, 310, 308, 305, 303, 301, 298, 296, 293, 290, 287, 284, 281, 278, 275, 271, 268, 264, 260, 256, 251, 246, 241, 236, 230, 223, 216, 208, 199, 188, 174, 157, 131]

private def q10Low : 2*w (365-1)+2 < 146355263 := by decide +kernel
private def q10High : 146355263 < w 433+2 := by decide +kernel

set_option maxRecDepth 10000 in
private def q10Check0 : ∀ i ∈ range 12,
    check 146355263 (365+(0+i)) (q10Cuts[0+i]?.getD 0) := by decide +kernel

set_option maxRecDepth 10000 in
private def q10Check12 : ∀ i ∈ range 12,
    check 146355263 (365+(12+i)) (q10Cuts[12+i]?.getD 0) := by decide +kernel

set_option maxRecDepth 10000 in
private def q10Check24 : ∀ i ∈ range 12,
    check 146355263 (365+(24+i)) (q10Cuts[24+i]?.getD 0) := by decide +kernel

set_option maxRecDepth 10000 in
private def q10Check36 : ∀ i ∈ range 12,
    check 146355263 (365+(36+i)) (q10Cuts[36+i]?.getD 0) := by decide +kernel

set_option maxRecDepth 10000 in
private def q10Check48 : ∀ i ∈ range 12,
    check 146355263 (365+(48+i)) (q10Cuts[48+i]?.getD 0) := by decide +kernel

set_option maxRecDepth 10000 in
private def q10Check60 : ∀ i ∈ range 8,
    check 146355263 (365+(60+i)) (q10Cuts[60+i]?.getD 0) := by decide +kernel

private theorem q10 (x y : ℕ) (order : x ≤ y) (_hy : y < 490) :
    w x + w y + 2 ≠ 146355263 := by
  by_cases low : y < 365
  · have hy := wmon (show y ≤ 365-1 by omega)
    have hx := wmon order
    have cap := q10Low
    omega
  by_cases high : 433 ≤ y
  · have hy := wmon high
    have cap := q10High
    omega
  by_cases t0 : y < 377
  ·
    have cert := q10Check0 (y-365) (mem_range.mpr (by omega))
    rw [show 365+(0+(y-365)) = y by omega] at cert
    exact excludes order cert
  by_cases t12 : y < 389
  ·
    have cert := q10Check12 (y-377) (mem_range.mpr (by omega))
    rw [show 365+(12+(y-377)) = y by omega] at cert
    exact excludes order cert
  by_cases t24 : y < 401
  ·
    have cert := q10Check24 (y-389) (mem_range.mpr (by omega))
    rw [show 365+(24+(y-389)) = y by omega] at cert
    exact excludes order cert
  by_cases t36 : y < 413
  ·
    have cert := q10Check36 (y-401) (mem_range.mpr (by omega))
    rw [show 365+(36+(y-401)) = y by omega] at cert
    exact excludes order cert
  by_cases t48 : y < 425
  ·
    have cert := q10Check48 (y-413) (mem_range.mpr (by omega))
    rw [show 365+(48+(y-413)) = y by omega] at cert
    exact excludes order cert
  have cert := q10Check60 (y-425) (mem_range.mpr (by omega))
  rw [show 365+(60+(y-425)) = y by omega] at cert
  exact excludes order cert

private def q11Cuts : Array ℕ := #[363, 362, 361, 360, 359, 357, 356, 355, 354, 353, 352, 350, 349, 348, 347, 345, 344, 343, 341, 340, 338, 337, 335, 334, 332, 331, 329, 327, 326, 324, 322, 320, 318, 316, 314, 312, 310, 308, 306, 303, 301, 298, 296, 293, 290, 288, 285, 282, 278, 275, 272, 268, 264, 260, 256, 252, 247, 242, 236, 230, 224, 216, 208, 199, 189, 176, 159, 133]

private def q11Low : 2*w (365-1)+2 < 146461052 := by decide +kernel
private def q11High : 146461052 < w 433+2 := by decide +kernel

set_option maxRecDepth 10000 in
private def q11Check0 : ∀ i ∈ range 12,
    check 146461052 (365+(0+i)) (q11Cuts[0+i]?.getD 0) := by decide +kernel

set_option maxRecDepth 10000 in
private def q11Check12 : ∀ i ∈ range 12,
    check 146461052 (365+(12+i)) (q11Cuts[12+i]?.getD 0) := by decide +kernel

set_option maxRecDepth 10000 in
private def q11Check24 : ∀ i ∈ range 12,
    check 146461052 (365+(24+i)) (q11Cuts[24+i]?.getD 0) := by decide +kernel

set_option maxRecDepth 10000 in
private def q11Check36 : ∀ i ∈ range 12,
    check 146461052 (365+(36+i)) (q11Cuts[36+i]?.getD 0) := by decide +kernel

set_option maxRecDepth 10000 in
private def q11Check48 : ∀ i ∈ range 12,
    check 146461052 (365+(48+i)) (q11Cuts[48+i]?.getD 0) := by decide +kernel

set_option maxRecDepth 10000 in
private def q11Check60 : ∀ i ∈ range 8,
    check 146461052 (365+(60+i)) (q11Cuts[60+i]?.getD 0) := by decide +kernel

private theorem q11 (x y : ℕ) (order : x ≤ y) (_hy : y < 490) :
    w x + w y + 2 ≠ 146461052 := by
  by_cases low : y < 365
  · have hy := wmon (show y ≤ 365-1 by omega)
    have hx := wmon order
    have cap := q11Low
    omega
  by_cases high : 433 ≤ y
  · have hy := wmon high
    have cap := q11High
    omega
  by_cases t0 : y < 377
  ·
    have cert := q11Check0 (y-365) (mem_range.mpr (by omega))
    rw [show 365+(0+(y-365)) = y by omega] at cert
    exact excludes order cert
  by_cases t12 : y < 389
  ·
    have cert := q11Check12 (y-377) (mem_range.mpr (by omega))
    rw [show 365+(12+(y-377)) = y by omega] at cert
    exact excludes order cert
  by_cases t24 : y < 401
  ·
    have cert := q11Check24 (y-389) (mem_range.mpr (by omega))
    rw [show 365+(24+(y-389)) = y by omega] at cert
    exact excludes order cert
  by_cases t36 : y < 413
  ·
    have cert := q11Check36 (y-401) (mem_range.mpr (by omega))
    rw [show 365+(36+(y-401)) = y by omega] at cert
    exact excludes order cert
  by_cases t48 : y < 425
  ·
    have cert := q11Check48 (y-413) (mem_range.mpr (by omega))
    rw [show 365+(48+(y-413)) = y by omega] at cert
    exact excludes order cert
  have cert := q11Check60 (y-425) (mem_range.mpr (by omega))
  rw [show 365+(60+(y-425)) = y by omega] at cert
  exact excludes order cert

private theorem checked (q : ℕ) (hq : q ∈ ([140121294, 142603475, 143064283, 144242410, 144378921, 144703218, 145200742, 145595828, 146000244, 146017856, 146355263, 146461052] : List ℕ))
    (x y : ℕ) (order : x ≤ y) (inside : y < 490) : w x + w y + 2 ≠ q := by
  have alternatives : q = 140121294 ∨ q = 142603475 ∨ q = 143064283 ∨ q = 144242410 ∨ q = 144378921 ∨ q = 144703218 ∨ q = 145200742 ∨ q = 145595828 ∨ q = 146000244 ∨ q = 146017856 ∨ q = 146355263 ∨ q = 146461052 := by
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using hq
  rcases alternatives with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact q0 x y order inside
  · exact q1 x y order inside
  · exact q2 x y order inside
  · exact q3 x y order inside
  · exact q4 x y order inside
  · exact q5 x y order inside
  · exact q6 x y order inside
  · exact q7 x y order inside
  · exact q8 x y order inside
  · exact q9 x y order inside
  · exact q10 x y order inside
  · exact q11 x y order inside

private theorem no_pair {q x y : ℕ} (qx : q ∈ ([140121294, 142603475, 143064283, 144242410, 144378921, 144703218, 145200742, 145595828, 146000244, 146017856, 146355263, 146461052] : List ℕ))
    (xl : x < 490) (yl : y < 490) : w x + w y + 2 ≠ q := by
  by_cases order : x ≤ y
  · exact checked q qx x y order yl
  · intro eq
    exact checked q qx y x (by omega) xl (by omega)

theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro q qx member
  obtain ⟨s, hs, eq⟩ := mem_image.mp (mem_filter.mp member).1
  obtain ⟨contained, size⟩ := mem_powersetCard.mp hs
  obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp size
  have hx := contained (show x ∈ ({x,y}:Finset ℕ) by simp)
  have hy := contained (show y ∈ ({x,y}:Finset ℕ) by simp)
  exact no_pair qx (mem_range.mp (mem_filter.mp hx).1)
    (mem_range.mp (mem_filter.mp hy).1) (by simpa only [sum_pair ne, w] using eq)

end SparseNegativeNumeric

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := SparseNegativeNumeric.answer
