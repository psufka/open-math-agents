import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R2

/-! In a prime-power residue ring, one of the factors x-1 and x+1 is a unit. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R2.H1 := by
  intro p k q e hp odd hk
  let R := ZMod (p^k)
  let x : R := (q : R)^e
  have p2 := hp.two_le
  have noTwo : ¬ p ∣ 2 := fun h => by
    have := Nat.le_of_dvd (by decide : 0 < 2) h
    omega
  have neq : (-1 : R) ≠ 1 := by
    intro h
    have z : ((2 : ℕ) : R) = 0 := by push_cast; linear_combination -h
    exact noTwo ((dvd_pow_self p (by omega : k ≠ 0)).trans
      ((ZMod.natCast_eq_zero_iff 2 (p^k)).mp z))
  have cast : p^k ∣ 1+q^e ↔ x = -1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    change 1+x=0 ↔ x= -1
    constructor <;> intro h <;> linear_combination h
  rw [cast]
  constructor
  · intro yes
    have twice : orderOf (q : R) ∣ 2*e := by
      apply orderOf_dvd_of_pow_eq_one
      rw [Nat.mul_comm 2 e, pow_mul]
      change x^2=1
      rw [yes]
      norm_num
    have once : ¬orderOf (q : R) ∣ e := fun h =>
      neq (yes.symm.trans (orderOf_dvd_iff_pow_eq_one.mp h))
    refine ⟨?_, twice, once⟩
    intro zero
    rw [zero, zero_dvd_iff] at twice once
    exact once (by omega)
  · rintro ⟨_, twice, once⟩
    have sq := orderOf_dvd_iff_pow_eq_one.mp twice
    rw [Nat.mul_comm 2 e, pow_mul] at sq
    change x^2=1 at sq
    have prod : (x-1)*(x+1)=0 := by linear_combination sq
    by_cases hd : p ∣ q^e+1
    · have hpos : 1 ≤ q^e := by
        have := Nat.le_of_dvd (Nat.succ_pos (q^e)) hd
        omega
      have other : ¬p ∣ q^e-1 := fun h => by
        have diff := Nat.dvd_sub hd h
        rw [show (q^e+1)-(q^e-1) = 2 by omega] at diff
        exact noTwo diff
      have unit : IsUnit (x-1) := by
        simpa [x, Nat.cast_sub hpos] using
          (ZMod.isUnit_natCast_iff_not_dvd_pow (d:=k) hp (by omega)).2 other
      linear_combination unit.mul_right_eq_zero.mp prod
    · have unit : IsUnit (x+1) := by
        simpa [x] using (ZMod.isUnit_natCast_iff_not_dvd_pow (d:=k) hp (by omega)).2 hd
      exact (once (orderOf_dvd_iff_pow_eq_one.mpr
        (sub_eq_zero.mp (unit.mul_left_eq_zero.mp prod)))).elim
