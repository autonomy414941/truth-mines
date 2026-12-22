module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Thermal.Mode
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Thermal.Insertion

/-!
# Connected thermal correlations
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.ThermalTransfer

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : ThermalTransfer H)

theorem hasSum_mean {p w : ℕ} (h : w < p) (A : H →L[ℂ] H) :
    HasSum (fun i => ((T.value i ^ (p-w) / T.Z p : ℝ) : ℂ) *
      ⟪T.basis i, A (T.basis i)⟫_ℂ) (T.mean p w A) := by
  refine ((T.hasSum_insertTrace _ (Nat.sub_pos_of_lt h) A).div_const
    (T.Z p : ℂ)).congr_fun fun i => ?_
  rw [Complex.ofReal_div, div_mul_eq_mul_div]

theorem hasSum_mean_ordered {p w : ℕ} (h : w < p) (A : H →L[ℂ] H) :
    HasSum (fun i => ⟪T.basis i, (A * T.op ^ (p-w)) (T.basis i)⟫_ℂ / (T.Z p : ℂ))
      (T.mean p w A) := by
  refine (T.hasSum_mean h _).congr_fun fun i => ?_
  rw [mul_apply_eq_comp, T.op_pow_basis, map_smul, inner_smul_right, Complex.ofReal_div,
    div_mul_eq_mul_div]

theorem mean_center {p w : ℕ} (h : w < p) (A : H →L[ℂ] H) :
    T.mean p w (T.center p w A) = 0 :=
  (T.hasSum_mean h _).unique (T.hasSum_center p w h A)

theorem mean_star {p w : ℕ} (h : w < p) (A : H →L[ℂ] H) :
    T.mean p w (star A) = star (T.mean p w A) := by
  refine (T.hasSum_mean h _).unique
    ((Complex.conjCLE.toContinuousLinearMap.hasSum (T.hasSum_mean h A)).congr_fun fun i => ?_)
  simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_mul, Complex.conj_ofReal,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right, inner_conj_symm]

theorem center_star {p w : ℕ} (h : w < p) (A : H →L[ℂ] H) :
    T.center p w (star A) = star (T.center p w A) := by
  rw [center, T.mean_star h, center, star_sub, star_smul,
    show star (T.op ^ w) = T.op ^ w from T.positive.isSelfAdjoint.pow w]

/-- Thermal centering subtracts exactly the squared modulus of the
one-point function from the two-point function at any admissible delay. -/
theorem covariance_eq {p w n : ℕ} (h : 2*w+n < p) (A : H →L[ℂ] H) :
    T.covariance p w n A = T.pair p w n A - (‖T.mean p w A‖ : ℂ)^2 := by
  have hmean := T.hasSum_mean (show w < p by omega) A
  have hmass : HasSum (fun i => (T.mass p i : ℂ)) 1 := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one] using
      Complex.ofRealCLM.hasSum (T.hasSum_mass (show 0 < p by omega))
  let m := T.mean p w A
  have hs := (((T.hasSum_pair p w n h A).sub (hmean.mul_left (starRingEnd ℂ m))).sub
    ((Complex.conjCLE.toContinuousLinearMap.hasSum hmean).mul_left m)).add
      (hmass.mul_left ((starRingEnd ℂ m) * m))
  have he : T.pair p w n A - (starRingEnd ℂ m) * T.mean p w A -
      m * Complex.conjCLE.toContinuousLinearMap (T.mean p w A) + (starRingEnd ℂ m * m) * 1 =
      T.pair p w n A - (‖T.mean p w A‖ : ℂ)^2 := by
    simp only [m, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply]
    rw [← Complex.conj_mul']
    ring
  rw [he] at hs
  refine (T.hasSum_pair p w n h (T.center p w A)).unique (hs.congr_fun fun i => ?_)
  have hex : T.value i ^ (p-w) =
      T.value i ^ (p-(2*w+n)) * (T.value i ^ n * T.value i ^ w) := by
    rw [← pow_add, ← pow_add, show p-(2*w+n)+(n+w) = p-w by omega]
  have hep : T.value i ^ p = T.value i ^ (p-w) * T.value i ^ w := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have hinner : ⟪T.basis i, (T.op ^ n) (A (T.basis i))⟫_ℂ =
      (T.value i ^ n : ℝ) * ⟪T.basis i, A (T.basis i)⟫_ℂ := by
    rw [← T.self_pow, T.op_pow_basis, inner_smul_left, Complex.conj_ofReal]
  simp only [row, center, sub_apply, smul_apply, T.op_pow_basis, map_sub, map_smul,
    inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hinner,
    inner_self_eq_norm_sq_to_K, T.basis.orthonormal.1 i, RCLike.ofReal_one, one_pow,
    ← inner_conj_symm (A (T.basis i)) (T.basis i), mass, hep, hex,
    ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
    Complex.ofReal_div, Complex.ofReal_mul, map_mul, map_div₀, Complex.conj_ofReal, m]
  ring

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.ThermalTransfer
