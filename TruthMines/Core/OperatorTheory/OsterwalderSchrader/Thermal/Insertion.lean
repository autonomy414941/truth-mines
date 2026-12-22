module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Thermal.Data

/-!
# Spectral series for slab means and reflected insertions
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.ThermalTransfer

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : ThermalTransfer H)

/-- The diagonal is trace summable as soon as there is one free step. -/
theorem hasSum_insertTrace (n : ℕ) (hn : 0 < n) (A : H →L[ℂ] H) :
    HasSum (fun i => (T.value i ^ n : ℝ) * ⟪T.basis i, A (T.basis i)⟫_ℂ)
      (T.insertTrace n A) := by
  apply Summable.hasSum
  refine Summable.of_norm_bounded ((T.powers n hn).summable.mul_right ‖A‖) ?_
  intro i
  have h := T.basis.orthonormal.1 i
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (T.nonneg i) n)]
  refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm ..).trans ?_) (pow_nonneg (T.nonneg i) _)
  simpa only [h, one_mul, mul_one] using A.le_opNorm (T.basis i)

theorem op_pow_basis (n : ℕ) (i : T.Index) :
    (T.op ^ n) (T.basis i) = ((T.value i ^ n : ℝ) : ℂ) • T.basis i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, T.eigen, smul_smul,
      pow_succ, Complex.ofReal_mul]

theorem self_pow (n : ℕ) (x y : H) :
    ⟪(T.op ^ n) x, y⟫_ℂ = ⟪x, (T.op ^ n) y⟫_ℂ := by
  have h : star (T.op ^ n) = T.op ^ n := T.positive.isSelfAdjoint.pow n
  rw [ContinuousLinearMap.star_eq_adjoint] at h
  rw [← ContinuousLinearMap.adjoint_inner_left, h]

theorem hasSum_center (p w : ℕ) (hp : w < p) (A : H →L[ℂ] H) :
    HasSum (fun i => ((T.value i ^ (p-w) / T.Z p : ℝ) : ℂ) *
      ⟪T.basis i, T.center p w A (T.basis i)⟫_ℂ) 0 := by
  have hmean : HasSum (fun i => ((T.value i ^ (p-w) : ℝ) : ℂ) *
      ⟪T.basis i, A (T.basis i)⟫_ℂ / (T.Z p : ℂ)) (T.mean p w A) :=
    (T.hasSum_insertTrace _ (Nat.sub_pos_of_lt hp) A).div_const _
  have hZ : (T.Z p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (T.pos p (by omega)).ne'
  have hpow : HasSum (fun i => ((T.value i ^ p : ℝ) : ℂ)) (T.Z p : ℂ) :=
    Complex.ofRealCLM.hasSum (T.powers p (by omega))
  have hs := hmean.sub ((hpow.div_const (T.Z p : ℂ)).mul_left (T.mean p w A))
  rw [div_self hZ, mul_one, sub_self] at hs
  refine hs.congr_fun fun i => ?_
  simp only [center, sub_apply, smul_apply,
    T.op_pow_basis, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K,
    T.basis.orthonormal.1 i, RCLike.ofReal_one, one_pow, mul_one, Complex.ofReal_div]
  rw [show T.value i ^ p = T.value i ^ (p-w) * T.value i ^ w by
    rw [← pow_add, Nat.sub_add_cancel hp.le], Complex.ofReal_mul]
  ring

/-- Each outer mode in the reflected pair carries a thermal weight. -/
def row (p w n : ℕ) (A : H →L[ℂ] H) (i : T.Index) : ℂ :=
  ((T.value i ^ (p-(2*w+n)) / T.Z p : ℝ) : ℂ) *
    ⟪A (T.basis i), (T.op ^ n) (A (T.basis i))⟫_ℂ

theorem hasSum_pair (p w n : ℕ) (h : 2*w+n < p) (A : H →L[ℂ] H) :
    HasSum (T.row p w n A) (T.pair p w n A) := by
  refine ((T.hasSum_insertTrace _ (Nat.sub_pos_of_lt h)
    (star A * T.op ^ n * A)).div_const (T.Z p : ℂ)).congr_fun fun i => ?_
  simp only [row, Complex.ofReal_div, mul_apply_eq_comp,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  ring

/-- Real diagonal used to estimate a reflected pair with even delay. -/
def diagonal (p w n : ℕ) (A : H →L[ℂ] H) (i : T.Index) : ℝ :=
  T.value i ^ (p-(2*w+2*n)) / T.Z p * ‖(T.op ^ n) (A (T.basis i))‖ ^ 2

theorem diagonal_nonneg {p : ℕ} (hp : 0 < p) (w n : ℕ) (A : H →L[ℂ] H) (i : T.Index) :
    0 ≤ T.diagonal p w n A i :=
  mul_nonneg (div_nonneg (pow_nonneg (T.nonneg _) _) (T.pos _ hp).le) (sq_nonneg _)

theorem row_even (p w n : ℕ) (A : H →L[ℂ] H) (i : T.Index) :
    T.row p w (2*n) A i = (T.diagonal p w n A i : ℂ) := by
  have h : ⟪A (T.basis i), (T.op ^ (2*n)) (A (T.basis i))⟫_ℂ =
      (‖(T.op ^ n) (A (T.basis i))‖ : ℂ) ^ 2 := by
    rw [two_mul, pow_add, mul_apply_eq_comp, ← T.self_pow,
      inner_self_eq_norm_sq_to_K]
    rfl
  rw [row, h, diagonal, Complex.ofReal_mul, Complex.ofReal_pow]

theorem hasSum_diagonal (p w n : ℕ) (h : 2*w+2*n < p) (A : H →L[ℂ] H) :
    HasSum (T.diagonal p w n A) ‖T.pair p w (2*n) A‖ := by
  have hs : HasSum (fun i => (T.diagonal p w n A i : ℂ)) (T.pair p w (2*n) A) :=
    (T.hasSum_pair _ _ _ h A).congr_fun fun i => (T.row_even ..).symm
  have hr : HasSum (T.diagonal p w n A) (T.pair p w (2*n) A).re := by
    simpa only [Complex.reCLM_apply, Complex.ofReal_re] using Complex.reCLM.hasSum hs
  have hnr := hr.nonneg (T.diagonal_nonneg (by omega) w n A)
  have he : ((T.pair p w (2*n) A).re : ℂ) = T.pair p w (2*n) A :=
    (Complex.ofRealCLM.hasSum hr).unique hs
  rw [← he, Complex.norm_real, Real.norm_of_nonneg hnr]
  exact hr

@[simp] theorem diagonal_zero (p w : ℕ) (A : H →L[ℂ] H) (i : T.Index) :
    T.diagonal p w 0 A i = T.value i ^ (p-2*w) / T.Z p * ‖A (T.basis i)‖ ^ 2 := by
  simp [diagonal]

theorem hasSum_diagonal_zero (p w : ℕ) (h : 2*w < p) (A : H →L[ℂ] H) :
    HasSum (T.diagonal p w 0 A) ‖T.pair p w 0 A‖ := by
  simpa using T.hasSum_diagonal p w 0 (by omega) A

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.ThermalTransfer

