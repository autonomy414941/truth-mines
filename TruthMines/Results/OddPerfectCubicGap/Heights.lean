module

public import TruthMines.Results.OddPerfectCubicGap.Basic

/-!
# Consequences of the simultaneous height estimates

The contracting comparison at the full prime power bounds the size of `p^n`.
The corresponding comparison at the prime bounds the size of `p`. When the
cofactor `k` equals one, periodicity reduces the number of coordinates to `a`,
giving a lower bound for `n` outside an explicit set of primes.
-/

@[expose] public section

namespace TruthMines.Results.OddPerfectCubicGap

namespace Frame
variable (F : Frame)

theorem M_size : 2 * F.W * (F.S+1) ≤ 2^(4*F.b) := by
  calc
    _ ≤ 4 * (F.S * F.W) := by
      have := Nat.le_mul_of_pos_left F.W F.hS
      nlinarith
    _ ≤ 2^2 * 2^F.b := Nat.mul_le_mul_left 4 F.budget
    _ ≤ _ := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by have := F.b10; omega)

theorem W_succ : F.W + 1 ≤ 2^(4*F.b) := by
  refine le_trans ?_ F.M_size
  have := F.hW
  nlinarith [Nat.le_mul_of_pos_left F.W F.hS]

theorem exceptional_size : F.W * (F.D+F.S) ≤ 2^(F.b + Nat.log 2 F.D + 1) := by
  calc
    _ ≤ (F.S * F.W) * (F.D+1) := by
      have := Nat.mul_le_mul_right F.D (Nat.le_mul_of_pos_left F.W F.hS)
      nlinarith only [this]
    _ ≤ 2^F.b * 2^(Nat.log 2 F.D + 1) :=
      Nat.mul_le_mul F.budget (Nat.lt_pow_succ_log_self (by decide) _)
    _ = _ := by rw [← pow_add,add_assoc]

end Frame

namespace Row
variable {F : Frame} (P : Row F)

theorem lift_abs : |(P.k : ℤ)*(1-P.p)| = (P.k : ℤ)*(P.p-1) := by
  rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg P.k),
    abs_of_nonpos (by have := P.p3; omega), neg_sub]

theorem lift_strict : 1 < |(P.k : ℤ)*(1-P.p)| := by
  rw [P.lift_abs]
  have h : (1 : ℤ) ≤ P.k := by exact_mod_cast P.hk
  have hp := P.p3
  nlinarith [show (2 : ℤ) ≤ (P.p : ℤ)-1 by omega]

/-- In a periodic row, the only exception to the short box is a prime
dividing a fixed integer that depends on the frame. -/
theorem p_le_periodic (hk : P.k = 1) (he : ¬P.p ∣ F.W*(F.D+F.S)) :
    P.p ≤ 2^(4*F.b*P.a) := by
  rw [pow_mul]
  have hc := P.short
  rw [hk,one_mul] at hc
  apply periodic_box P.prime P.ha F.hS F.hW F.M_size (P.step.of_dvd P.pdvd) hc
  intro hr
  have hdiv := P.pdvd.trans P.receives
  exact he (Nat.modEq_zero_iff_dvd.mp
    ((((series_mod_one hr F.D).add_right F.S).mul_left F.W).symm.trans
      (Nat.modEq_zero_iff_dvd.mpr hdiv)))

theorem p_le : P.p ≤ 2^(10*F.b*F.D) := by
  by_cases he : P.p ∣ F.W*(F.D+F.S)
  · refine (Nat.le_of_dvd (Nat.mul_pos F.hW (by have := F.hD; omega)) he).trans ?_
    refine F.exceptional_size.trans (Nat.pow_le_pow_right (by decide) ?_)
    nlinarith [Nat.le_mul_of_pos_right F.b F.hD,Nat.le_mul_of_pos_left F.D F.hb,
      Nat.log_le_self 2 F.D,F.hb]
  by_cases hk : P.k = 1
  · exact (P.p_le_periodic hk he).trans (Nat.pow_le_pow_right (by decide)
      (by nlinarith [Nat.mul_le_mul_left F.b P.haD.le]))
  have hM : |(P.k : ℤ)| + 1 ≤ ((2^(4*F.b) : ℕ) : ℤ) := by
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast (Nat.succ_le_succ P.hkW).trans F.W_succ
  have hstrict : 1 < |(P.k : ℤ)| := by
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    have := P.hk
    omega
  have hc := Int.natCast_modEq_iff.mpr P.short
  push_cast at hc
  have hh := contracted_box P.prime.pos P.ha F.hD F.hS F.hW F.M_size
    (P.step.of_dvd P.pdvd) hc hstrict hM
  rw [← pow_mul] at hh
  exact hh.trans (Nat.pow_le_pow_right (by decide)
    (by nlinarith [Nat.mul_le_mul_left F.b P.haD.le]))

include P in
/-- At the higher precision we can charge the cost of the new coefficient
to the bound on `p` already obtained at the lower precision. -/
theorem r_bits : F.R ≤ 32*F.b*F.D^2 := by
  have hC : (P.k : ℤ) * (1-P.p) * (F.r : ℤ)^P.a ≡ 1 [ZMOD ((P.p^P.n : ℕ) : ℤ)] := by
    push_cast
    exact P.short_lifted
  have hM : |(P.k : ℤ)*(1-P.p)| + 1 ≤ ((2^(4*F.b)*P.p : ℕ) : ℤ) := by
    rw [P.lift_abs]
    have hkp : P.k*P.p ≤ 2^(4*F.b)*P.p :=
      Nat.mul_le_mul_right _ (P.hkW.trans ((Nat.le_succ _).trans F.W_succ))
    zify at hkp
    push_cast
    have := P.hk
    linarith
  have hbox := contracted_box (pow_pos P.prime.pos _) P.ha F.hD F.hS F.hW
    (F.M_size.trans (Nat.le_mul_of_pos_right _ P.prime.pos)) P.step hC P.lift_strict hM
  have h := calc
    2^F.R ≤ F.r := F.Rle
    _ ≤ F.r^P.a := Nat.le_self_pow P.ha.ne' _
    _ ≤ 2*P.p^P.n := P.upper'.le
    _ ≤ 2*(2^(4*F.b)*2^(10*F.b*F.D))^(F.D+P.a) :=
      Nat.mul_le_mul_left _ (hbox.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ P.p_le) _))
    _ = 2^((4*F.b+10*F.b*F.D)*(F.D+P.a)+1) := by
      rw [← pow_add,← pow_mul,pow_succ,mul_comm]
  have hi := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp h
  have hh : 4*F.b+10*F.b*F.D ≤ 14*F.b*F.D := by
    nlinarith only [Nat.le_mul_of_pos_right F.b F.hD]
  have ha : F.D+P.a ≤ 2*F.D := by have := P.haD; omega
  have hp : 0 < F.b*F.D^2 := Nat.mul_pos F.hb (pow_pos F.hD _)
  nlinarith only [hi,hp,Nat.mul_le_mul hh ha]

theorem long_length (hk : P.k = 1) (he : ¬P.p ∣ F.W*(F.D+F.S)) :
    F.R ≤ 5*F.b*P.n := by
  have h := calc
    2^(F.R*P.a) ≤ F.r^P.a := by rw [pow_mul]; exact Nat.pow_le_pow_left F.Rle _
    _ ≤ 2*P.p^P.n := P.upper'.le
    _ ≤ 2*(2^(4*F.b*P.a))^P.n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (P.p_le_periodic hk he) _)
    _ = 2^((4*F.b*P.a)*P.n+1) := by rw [← pow_mul,pow_succ,mul_comm]
  have hi := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp h
  apply Nat.le_of_mul_le_mul_right _ P.ha
  have hp : 0 < F.b*P.a*P.n := Nat.mul_pos (Nat.mul_pos F.hb P.ha) P.hn
  nlinarith only [hi,hp]

end Row
end TruthMines.Results.OddPerfectCubicGap
