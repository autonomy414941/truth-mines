-- SPDX-License-Identifier: MIT
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.TateCurve.ComplexGroupLaw
public import TruthMines.Core.NumberTheory.EllipticArithmetic.ShortAffineCoordinates
public import TruthMines.Core.NumberTheory.EllipticArithmetic.ShortHomothety
public import TruthMines.Core.AlgebraicGeometry.Hodge.ComplexTori.GenusOne
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-! # Scaled complex elliptic parametrization

The existing Tate short-point map induces the actual additive point map
from the complex plane with arbitrary positive real period. Its kernel
is the shared genus-one period lattice; the scaled coordinates satisfy
the genuine cubic, parity, periodicity and holomorphic derivative
identities. This is the adopted analytic parametrization, without a
claim about the arithmetic regulator or real uniformization existence. -/

@[expose] public section

noncomputable section

open Filter Topology Complex Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Topology

open TruthMines.Core.NumberTheory.EllipticArithmetic

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.TateCurve

local notation "periodLattice" => (fun (a : ℝ) (b : ℂ) =>
  (TruthMines.Core.AlgebraicGeometry.Hodge.pairPeriodLattice (a : ℂ) b : Set ℂ))

/-- Exponential uniformizing coordinate `u(z) = exp(2 π i z / ω₁)`. -/
def uParam (ω₁ : ℝ) (z : ℂ) : ℂ :=
  cexp (2 * Real.pi * I * z / (ω₁ : ℂ))

/-- Scaling factor `λ = 2 π i / ω₁`. -/
def scaleLam (ω₁ : ℝ) : ℂ :=
  2 * Real.pi * I / (ω₁ : ℂ)

theorem scaleLam_ne_zero {ω₁ : ℝ} (hω₁ : 0 < ω₁) : scaleLam ω₁ ≠ 0 := by
  unfold scaleLam
  exact div_ne_zero
    (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr hω₁.ne')

theorem uParam_eq_cexp_scaleLam (ω₁ : ℝ) (z : ℂ) :
    uParam ω₁ z = cexp (scaleLam ω₁ * z) := by
  unfold uParam scaleLam
  congr 1; ring

theorem uParam_ne_zero (ω₁ : ℝ) (z : ℂ) : uParam ω₁ z ≠ 0 :=
  Complex.exp_ne_zero _

/-- Unit wrapper for `uParam ω₁ z`. -/
def uParamUnit (ω₁ : ℝ) (z : ℂ) : ℂˣ :=
  Units.mk0 (uParam ω₁ z) (uParam_ne_zero ω₁ z)

theorem uParam_zero (ω₁ : ℝ) : uParam ω₁ 0 = 1 := by
  simp [uParam]

theorem uParam_add {ω₁ : ℝ} (_hω₁ : 0 < ω₁) (z₁ z₂ : ℂ) :
    uParam ω₁ (z₁ + z₂) = uParam ω₁ z₁ * uParam ω₁ z₂ := by
  simp only [uParam_eq_cexp_scaleLam, mul_add, Complex.exp_add]

theorem uParam_neg (ω₁ : ℝ) (z : ℂ) :
    uParam ω₁ (-z) = (uParam ω₁ z)⁻¹ := by
  simp only [uParam_eq_cexp_scaleLam, mul_neg, Complex.exp_neg]

theorem uParam_sub {ω₁ : ℝ} (hω₁ : 0 < ω₁) (z₁ z₂ : ℂ) :
    uParam ω₁ (z₁ - z₂) = uParam ω₁ z₁ * (uParam ω₁ z₂)⁻¹ := by
  rw [sub_eq_add_neg, uParam_add hω₁, uParam_neg]

theorem uParam_add_omega1 {ω₁ : ℝ} (hω₁ : 0 < ω₁) (z : ℂ) :
    uParam ω₁ (z + (ω₁ : ℂ)) = uParam ω₁ z := by
  have hω₁_ne : (ω₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω₁.ne'
  rw [uParam_add hω₁]
  have h1 : uParam ω₁ (ω₁ : ℂ) = 1 := by
    unfold uParam
    rw [mul_div_cancel_right₀ _ hω₁_ne]
    exact Complex.exp_two_pi_mul_I
  rw [h1, mul_one]

/-- Scaled Weierstrass `X_E(z) = (2 π i / ω₁)² · tateShortX(u(z), q)`. -/
def XE (ω₁ : ℝ) (q z : ℂ) : ℂ :=
  scaleLam ω₁ ^ 2 * tateShortX (uParam ω₁ z) q

/-- Scaled Weierstrass `Y_E(z) = (2 π i / ω₁)³ · tateShortY(u(z), q)` (`= ℘'(z)/2`). -/
def YE (ω₁ : ℝ) (q z : ℂ) : ℂ :=
  scaleLam ω₁ ^ 3 * tateShortY (uParam ω₁ z) q

/-- Scaled quasi-periodic `Z_E(z) = (2 π i / ω₁) · tateZeta(u(z), q)`. -/
def ZE (ω₁ : ℝ) (q z : ℂ) : ℂ :=
  scaleLam ω₁ * tateZeta (uParam ω₁ z) q

theorem XE_neg (ω₁ : ℝ) (q z : ℂ) :
    XE ω₁ q (-z) = XE ω₁ q z := by
  simp [XE, uParam_neg, tateShortX_inv]

theorem YE_neg (ω₁ : ℝ) {q : ℂ} (hq1 : ‖q‖ < 1) (z : ℂ) :
    YE ω₁ q (-z) = -YE ω₁ q z := by
  simp only [YE, uParam_neg, complex_tateShortY_inv hq1, mul_neg]

theorem ZE_neg {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane) {z : ℂ}
    (hz : z ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))) :
    ZE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) (-z) =
      -ZE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z := by
  have hu1 : uParam ω₁ z ≠ 1 := by
    intro h1
    apply hz
    apply (TruthMines.Core.AlgebraicGeometry.Hodge.mem_pairPeriodLattice_iff_exp
      (Complex.ofReal_ne_zero.mpr hω₁.ne') (τ : ℂ) z).mpr
    refine ⟨0, ?_⟩
    change (cexp (2 * Real.pi * I * (τ : ℂ))) ^ (0 : ℤ) * uParam ω₁ z = 1
    simp [h1]
  simp only [ZE, uParam_neg, complex_tateZeta_inv (uParam_ne_zero ω₁ z) hu1, mul_neg]

theorem XE_add_period {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane) (z : ℂ)
    {w : ℂ} (hw : w ∈ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))) :
    XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) (z + w) =
      XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z := by
  set q := cexp (2 * Real.pi * I * (τ : ℂ))
  have hq0 : q ≠ 0 := Complex.exp_ne_zero _
  have hq1 : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  obtain ⟨m, hm⟩ := (TruthMines.Core.AlgebraicGeometry.Hodge.mem_pairPeriodLattice_iff_exp
      (Complex.ofReal_ne_zero.mpr hω₁.ne') (τ : ℂ) w).mp hw
  have huw : uParam ω₁ w = q ^ (-m) := by
    rw [_root_.zpow_neg]
    have hm' : uParam ω₁ w * q ^ m = 1 := by rw [mul_comm]; exact hm
    exact (mul_eq_one_iff_eq_inv₀ (zpow_ne_zero m hq0)).mp hm'
  unfold XE
  rw [uParam_add hω₁, huw, mul_comm (uParam ω₁ z),
    complex_tateShortX_zpow_mul hq0 hq1 (-m)]

theorem YE_add_period {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane) (z : ℂ)
    {w : ℂ} (hw : w ∈ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))) :
    YE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) (z + w) =
      YE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z := by
  set q := cexp (2 * Real.pi * I * (τ : ℂ))
  have hq0 : q ≠ 0 := Complex.exp_ne_zero _
  have hq1 : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  obtain ⟨m, hm⟩ := (TruthMines.Core.AlgebraicGeometry.Hodge.mem_pairPeriodLattice_iff_exp
      (Complex.ofReal_ne_zero.mpr hω₁.ne') (τ : ℂ) w).mp hw
  have huw : uParam ω₁ w = q ^ (-m) := by
    rw [_root_.zpow_neg]
    have hm' : uParam ω₁ w * q ^ m = 1 := by rw [mul_comm]; exact hm
    exact (mul_eq_one_iff_eq_inv₀ (zpow_ne_zero m hq0)).mp hm'
  unfold YE
  rw [uParam_add hω₁, huw, mul_comm (uParam ω₁ z),
    complex_tateShortY_zpow_mul hq0 hq1 (-m)]

/-- Pointwise short Weierstrass cubic equation `YE(z)² = XE(z)³ + A · XE(z) + B` for
`z ∉ periodLattice ω₁ (ω₁ * τ)`. -/
theorem YE_sq_eq_cubic {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane) {A B : ℂ}
    (hA : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = A)
    (hB : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = B)
    {z : ℂ} (hz : z ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))) :
    YE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z ^ 2 =
      XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z ^ 3 +
        A * XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z + B := by
  set q := cexp (2 * Real.pi * I * (τ : ℂ))
  have hq0 : 0 < ‖q‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
  have hq1 : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  have hu_not_pow : ∀ m : ℤ, q ^ m * uParam ω₁ z ≠ 1 := fun m hm ↦
    hz ((TruthMines.Core.AlgebraicGeometry.Hodge.mem_pairPeriodLattice_iff_exp
      (Complex.ofReal_ne_zero.mpr hω₁.ne') (τ : ℂ) z).mpr ⟨m, hm⟩)
  have hcub := complex_tateShortY_sq_eq_cubic hq0 hq1 (uParam_ne_zero ω₁ z) hu_not_pow
  unfold XE YE
  rw [← hA, ← hB]
  linear_combination (scaleLam ω₁) ^ 6 * hcub

/-- Analytic additive homomorphism `ℂ →+ (shortWeierstrassCurve A B).toAffine.Point` sending
`z ∈ periodLattice ω₁ (ω₁ * τ)` to `0` and `z ∉ periodLattice ω₁ (ω₁ * τ)` to `(XE z, YE z)`. -/
def ellipticParamPoint {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane) {A B : ℂ}
    (hA : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = A)
    (hB : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = B) (z : ℂ) :
    (shortWeierstrassCurve A B).toAffine.Point := by
  classical
  set q := cexp (2 * Real.pi * I * (τ : ℂ))
  have hq0 : 0 < ‖q‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
  have hq1 : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  let lamU : ℂˣ := Units.mk0 (scaleLam ω₁) (scaleLam_ne_zero hω₁)
  have hA' : tateShortA q = ((lamU⁻¹ : ℂˣ) : ℂ) ^ 4 * A := by
    rw [← hA, Units.val_inv_eq_inv_val]; dsimp [lamU]
    field_simp [scaleLam_ne_zero hω₁]
  have hB' : tateShortB q = ((lamU⁻¹ : ℂˣ) : ℂ) ^ 6 * B := by
    rw [← hB, Units.val_inv_eq_inv_val]; dsimp [lamU]
    field_simp [scaleLam_ne_zero hω₁]
  exact shortHomothetyEquiv (lamU⁻¹) hA' hB'
    (complexTateShortPoint hq0 hq1 (uParamUnit ω₁ z))

theorem ellipticParamPoint_eq_zero_iff {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane) {A B : ℂ}
    (hA : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = A)
    (hB : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = B) (z : ℂ) :
    ellipticParamPoint hω₁ τ hA hB z = 0 ↔ z ∈ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)) := by
  classical
  unfold ellipticParamPoint
  dsimp only
  rw [AddEquiv.map_eq_zero_iff, complexTateShortPoint_eq_zero_iff]
  exact (TruthMines.Core.AlgebraicGeometry.Hodge.mem_pairPeriodLattice_iff_exp
    (Complex.ofReal_ne_zero.mpr hω₁.ne') (τ : ℂ) z).symm

theorem ellipticParamPoint_of_not_mem {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane) {A B : ℂ}
    [hEll : (shortWeierstrassCurve A B).IsElliptic]
    (hA : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = A)
    (hB : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = B)
    {z : ℂ} (hz : z ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))) :
    ∃ hns : (shortWeierstrassCurve A B).toAffine.Nonsingular
        (XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z)
        (YE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z),
      ellipticParamPoint hω₁ τ hA hB z =
        Point.some (XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z)
          (YE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z) hns := by
  classical
  have hns : (shortWeierstrassCurve A B).toAffine.Nonsingular
      (XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z)
      (YE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z) := by
    rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, WeierstrassCurve.Affine.equation_iff]
    dsimp [shortWeierstrassCurve]
    linear_combination YE_sq_eq_cubic hω₁ τ hA hB hz
  refine ⟨hns, ?_⟩
  unfold ellipticParamPoint
  dsimp only
  have hu : ∀ m : ℤ, (cexp (2 * Real.pi * I * (τ : ℂ))) ^ m * ((uParamUnit ω₁ z : ℂˣ) : ℂ) ≠ 1 :=
    fun m hm ↦ hz ((TruthMines.Core.AlgebraicGeometry.Hodge.mem_pairPeriodLattice_iff_exp
      (Complex.ofReal_ne_zero.mpr hω₁.ne') (τ : ℂ) z).mpr ⟨m, hm⟩)
  rw [complexTateShortPoint_of_not_pow _ _ hu]
  simp [shortHomothetyEquiv, affineCurveEqPointEquiv, variableChangePointEquiv,
    variableChangePointFun, variableChangeX, variableChangeY, XE, YE, uParamUnit]

theorem ellipticParamPoint_add {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane) {A B : ℂ}
    (hA : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = A)
    (hB : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = B) (z₁ z₂ : ℂ) :
    ellipticParamPoint hω₁ τ hA hB (z₁ + z₂) =
      ellipticParamPoint hω₁ τ hA hB z₁ + ellipticParamPoint hω₁ τ hA hB z₂ := by
  classical
  unfold ellipticParamPoint
  dsimp only
  have hu : uParamUnit ω₁ (z₁ + z₂) = uParamUnit ω₁ z₁ * uParamUnit ω₁ z₂ :=
    Units.ext (uParam_add hω₁ z₁ z₂)
  rw [hu, complexTateShortPoint_mul, map_add]

/-- Bundled additive homomorphism `ℂ →+ (shortWeierstrassCurve A B).toAffine.Point`. -/
def ellipticParamAddHom {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane) {A B : ℂ}
    (hA : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = A)
    (hB : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = B) :
    ℂ →+ (shortWeierstrassCurve A B).toAffine.Point where
  toFun := ellipticParamPoint hω₁ τ hA hB
  map_zero' := (ellipticParamPoint_eq_zero_iff hω₁ τ hA hB 0).mpr ((TruthMines.Core.AlgebraicGeometry.Hodge.pairPeriodLattice _ _).zero_mem)
  map_add' := ellipticParamPoint_add hω₁ τ hA hB

theorem ellipticParamPoint_nsmul {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane) {A B : ℂ}
    (hA : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = A)
    (hB : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = B)
    (n : ℕ) (z : ℂ) :
    ellipticParamPoint hω₁ τ hA hB ((n : ℂ) * z) =
      n • ellipticParamPoint hω₁ τ hA hB z := by
  have h := map_nsmul (ellipticParamAddHom hω₁ τ hA hB) n z
  simpa [ellipticParamAddHom] using h

/-- Holomorphic derivative of `ZE` and `XE` at every `z ∉ periodLattice ω₁ (ω₁ * τ)`:
- `HasDerivAt (ZE ω₁ q) (scaleLam ω₁ ^ 2 * (tateShortX (uParam ω₁ z) q + 2 * tateS 1 q - 1/12)) z`,
- `HasDerivAt (XE ω₁ q) (2 * YE ω₁ q z) z`. -/
theorem hasDerivAt_ZE_and_XE {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    {z : ℂ} (hz : z ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))) :
    let q := cexp (2 * Real.pi * I * (τ : ℂ))
    HasDerivAt (ZE ω₁ q)
        (scaleLam ω₁ ^ 2 * (tateShortX (uParam ω₁ z) q + 2 * tateS 1 q - 1 / 12)) z ∧
      HasDerivAt (XE ω₁ q) (2 * YE ω₁ q z) z := by
  dsimp only
  set q := cexp (2 * Real.pi * I * (τ : ℂ))
  have hq1 : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  set u := uParam ω₁ z
  have hu0 : u ≠ 0 := uParam_ne_zero ω₁ z
  have hu_not_pow : ∀ m : ℤ, q ^ m * u ≠ 1 := fun m hm ↦
    hz ((TruthMines.Core.AlgebraicGeometry.Hodge.mem_pairPeriodLattice_iff_exp
      (Complex.ofReal_ne_zero.mpr hω₁.ne') (τ : ℂ) z).mpr ⟨m, hm⟩)
  obtain ⟨δ, M, hδ_pos, _, hM_pos, happrox⟩ :=
    complex_tateZeta_and_tateShortX_mul_one_add_approx hq1 hu0 hu_not_pow
  -- Auxiliary: `f_Z(t) = tateZeta (u * (1 + t)) q` has derivative `tateC 1 u q` at `t = 0`,
  -- and `f_X(t) = tateShortX (u * (1 + t)) q` has derivative `tateD 1 u q` at `t = 0`.
  have hd_fZ : HasDerivAt (fun t : ℂ ↦ tateZeta (u * (1 + t)) q) (tateC 1 u q) 0 := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add]
    let KZ : ℝ := M + ‖tateC 2 u q‖ + ‖tateC 3 u q‖ + ‖tateC 4 u q‖ + ‖tateC 5 u q‖
    have hO : (fun t : ℂ ↦ tateZeta (u * (1 + t)) q - tateZeta u q -
        ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (tateC 1 u q) t) =O[𝓝 0]
        (fun t : ℂ ↦ t ^ 2) := by
      refine Asymptotics.IsBigO.of_bound KZ ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (lt_min hδ_pos zero_lt_one)] with t ht
      rw [Metric.mem_ball, dist_zero_right] at ht
      have ht_δ : ‖t‖ ≤ δ := (ht.trans_le (min_le_left _ _)).le
      have ht_1 : ‖t‖ ≤ 1 := (ht.trans_le (min_le_right _ _)).le
      have hap := (happrox ht_δ).1
      have hsmul : ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (tateC 1 u q) t =
          tateC 1 u q * t := by simp [mul_comm]
      rw [hsmul]
      have hid : tateZeta (u * (1 + t)) q - tateZeta u q - tateC 1 u q * t =
          (tateZeta (u * (1 + t)) q -
            (tateZeta u q + tateC 1 u q * t + tateC 2 u q * t ^ 2 +
              tateC 3 u q * t ^ 3 + tateC 4 u q * t ^ 4 + tateC 5 u q * t ^ 5)) +
          t ^ 2 * (tateC 2 u q + tateC 3 u q * t + tateC 4 u q * t ^ 2 +
            tateC 5 u q * t ^ 3) := by ring
      rw [hid, norm_pow]
      have ht_p : ∀ m : ℕ, ‖t‖ ^ m ≤ 1 := fun m ↦ pow_le_one₀ (norm_nonneg t) ht_1
      have h62 : M * ‖t‖ ^ 6 ≤ M * ‖t‖ ^ 2 := by
        calc M * ‖t‖ ^ 6 = M * ‖t‖ ^ 2 * ‖t‖ ^ 4 := by ring
          _ ≤ M * ‖t‖ ^ 2 * 1 :=
              mul_le_mul_of_nonneg_left (ht_p 4) (mul_nonneg hM_pos.le (sq_nonneg _))
          _ = M * ‖t‖ ^ 2 := mul_one _
      have htail : ‖t ^ 2 * (tateC 2 u q + tateC 3 u q * t + tateC 4 u q * t ^ 2 +
          tateC 5 u q * t ^ 3)‖ ≤
          (‖tateC 2 u q‖ + ‖tateC 3 u q‖ + ‖tateC 4 u q‖ + ‖tateC 5 u q‖) * ‖t‖ ^ 2 := by
        rw [norm_mul, norm_pow, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have ha1 := norm_add_le (tateC 2 u q + tateC 3 u q * t + tateC 4 u q * t ^ 2)
          (tateC 5 u q * t ^ 3)
        have ha2 := norm_add_le (tateC 2 u q + tateC 3 u q * t) (tateC 4 u q * t ^ 2)
        have ha3 := norm_add_le (tateC 2 u q) (tateC 3 u q * t)
        have hm3 : ‖tateC 3 u q * t‖ ≤ ‖tateC 3 u q‖ := by
          rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) ht_1
        have hm4 : ‖tateC 4 u q * t ^ 2‖ ≤ ‖tateC 4 u q‖ := by
          rw [norm_mul, norm_pow]; exact mul_le_of_le_one_right (norm_nonneg _) (ht_p 2)
        have hm5 : ‖tateC 5 u q * t ^ 3‖ ≤ ‖tateC 5 u q‖ := by
          rw [norm_mul, norm_pow]; exact mul_le_of_le_one_right (norm_nonneg _) (ht_p 3)
        linarith
      have hadd := norm_add_le
        (tateZeta (u * (1 + t)) q -
          (tateZeta u q + tateC 1 u q * t + tateC 2 u q * t ^ 2 +
            tateC 3 u q * t ^ 3 + tateC 4 u q * t ^ 4 + tateC 5 u q * t ^ 5))
        (t ^ 2 * (tateC 2 u q + tateC 3 u q * t + tateC 4 u q * t ^ 2 + tateC 5 u q * t ^ 3))
      dsimp only [KZ]; linarith
    have ho2 : (fun t : ℂ ↦ t ^ 2) =o[𝓝 0] (fun t : ℂ ↦ t) := by
      refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hc] with t ht
      rw [Metric.mem_ball, dist_zero_right] at ht
      rw [norm_pow, sq]
      exact mul_le_mul_of_nonneg_right ht.le (norm_nonneg t)
    exact (hO.trans_isLittleO ho2).congr'
      (Filter.Eventually.of_forall fun t ↦ by simp [mul_comm]) Filter.EventuallyEq.rfl
  have hd_fX : HasDerivAt (fun t : ℂ ↦ tateShortX (u * (1 + t)) q) (tateD 1 u q) 0 := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add]
    let KX : ℝ := M + ‖tateD 2 u q‖ + ‖tateD 3 u q‖ + ‖tateD 4 u q‖
    have hO : (fun t : ℂ ↦ tateShortX (u * (1 + t)) q - tateShortX u q -
        ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (tateD 1 u q) t) =O[𝓝 0]
        (fun t : ℂ ↦ t ^ 2) := by
      refine Asymptotics.IsBigO.of_bound KX ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (lt_min hδ_pos zero_lt_one)] with t ht
      rw [Metric.mem_ball, dist_zero_right] at ht
      have ht_δ : ‖t‖ ≤ δ := (ht.trans_le (min_le_left _ _)).le
      have ht_1 : ‖t‖ ≤ 1 := (ht.trans_le (min_le_right _ _)).le
      have hap := (happrox ht_δ).2
      have hsmul : ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (tateD 1 u q) t =
          tateD 1 u q * t := by simp [mul_comm]
      rw [hsmul]
      have hid : tateShortX (u * (1 + t)) q - tateShortX u q - tateD 1 u q * t =
          (tateShortX (u * (1 + t)) q -
            (tateShortX u q + tateD 1 u q * t + tateD 2 u q * t ^ 2 +
              tateD 3 u q * t ^ 3 + tateD 4 u q * t ^ 4)) +
          t ^ 2 * (tateD 2 u q + tateD 3 u q * t + tateD 4 u q * t ^ 2) := by ring
      rw [hid, norm_pow]
      have ht_p : ∀ m : ℕ, ‖t‖ ^ m ≤ 1 := fun m ↦ pow_le_one₀ (norm_nonneg t) ht_1
      have h52 : M * ‖t‖ ^ 5 ≤ M * ‖t‖ ^ 2 := by
        calc M * ‖t‖ ^ 5 = M * ‖t‖ ^ 2 * ‖t‖ ^ 3 := by ring
          _ ≤ M * ‖t‖ ^ 2 * 1 :=
              mul_le_mul_of_nonneg_left (ht_p 3) (mul_nonneg hM_pos.le (sq_nonneg _))
          _ = M * ‖t‖ ^ 2 := mul_one _
      have htail : ‖t ^ 2 * (tateD 2 u q + tateD 3 u q * t + tateD 4 u q * t ^ 2)‖ ≤
          (‖tateD 2 u q‖ + ‖tateD 3 u q‖ + ‖tateD 4 u q‖) * ‖t‖ ^ 2 := by
        rw [norm_mul, norm_pow, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have ha1 := norm_add_le (tateD 2 u q + tateD 3 u q * t) (tateD 4 u q * t ^ 2)
        have ha2 := norm_add_le (tateD 2 u q) (tateD 3 u q * t)
        have hm3 : ‖tateD 3 u q * t‖ ≤ ‖tateD 3 u q‖ := by
          rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) ht_1
        have hm4 : ‖tateD 4 u q * t ^ 2‖ ≤ ‖tateD 4 u q‖ := by
          rw [norm_mul, norm_pow]; exact mul_le_of_le_one_right (norm_nonneg _) (ht_p 2)
        linarith
      have hadd := norm_add_le
        (tateShortX (u * (1 + t)) q -
          (tateShortX u q + tateD 1 u q * t + tateD 2 u q * t ^ 2 +
            tateD 3 u q * t ^ 3 + tateD 4 u q * t ^ 4))
        (t ^ 2 * (tateD 2 u q + tateD 3 u q * t + tateD 4 u q * t ^ 2))
      dsimp only [KX]; linarith
    have ho2 : (fun t : ℂ ↦ t ^ 2) =o[𝓝 0] (fun t : ℂ ↦ t) := by
      refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hc] with t ht
      rw [Metric.mem_ball, dist_zero_right] at ht
      rw [norm_pow, sq]
      exact mul_le_mul_of_nonneg_right ht.le (norm_nonneg t)
    exact (hO.trans_isLittleO ho2).congr'
      (Filter.Eventually.of_forall fun t ↦ by simp [mul_comm]) Filter.EventuallyEq.rfl
  -- Compose with `T(w) = cexp (scaleLam ω₁ * (w - z)) - 1`, which satisfies `T z = 0` and
  -- `HasDerivAt T (scaleLam ω₁) z`, and `u * (1 + T w) = uParam ω₁ w`:
  let T : ℂ → ℂ := fun w ↦ cexp (scaleLam ω₁ * (w - z)) - 1
  have hTz : T z = 0 := by simp [T]
  have hdT : HasDerivAt T (scaleLam ω₁) z := by
    have hlin : HasDerivAt (fun w : ℂ ↦ scaleLam ω₁ * (w - z)) (scaleLam ω₁ * 1) z :=
      ((hasDerivAt_id z).sub_const z).const_mul (scaleLam ω₁)
    have hexp := hlin.cexp
    simp only [sub_self, mul_zero, Complex.exp_zero, one_mul, mul_one] at hexp
    simpa only [T] using hexp.sub_const (1 : ℂ)
  have hu_T : ∀ w : ℂ, u * (1 + T w) = uParam ω₁ w := by
    intro w
    dsimp only [u, T]
    rw [add_sub_cancel, uParam_eq_cexp_scaleLam, uParam_eq_cexp_scaleLam, ← Complex.exp_add]
    congr 1; ring
  have hC1 : tateC 1 u q = tateShortX u q + 2 * tateS 1 q - 1 / 12 :=
    tateC_one_eq hu0 hu_not_pow
  have hD1 : tateD 1 u q = 2 * tateShortY u q := by
    unfold tateD
    rw [tateC_one_eq hu0 hu_not_pow, tateC_two_eq hu0 hu_not_pow]
    ring
  constructor
  · have hcomp := (hTz ▸ hd_fZ).comp z hdT
    have hmul := hcomp.const_mul (scaleLam ω₁)
    have hZE : HasDerivAt (ZE ω₁ q) (scaleLam ω₁ * (tateC 1 u q * scaleLam ω₁)) z :=
      hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ by
        dsimp only [ZE, Function.comp_def]; rw [hu_T w])
    convert hZE using 1
    rw [hC1]; ring
  · have hcomp := (hTz ▸ hd_fX).comp z hdT
    have hmul := hcomp.const_mul (scaleLam ω₁ ^ 2)
    have hXE : HasDerivAt (XE ω₁ q) (scaleLam ω₁ ^ 2 * (tateD 1 u q * scaleLam ω₁)) z :=
      hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ by
        dsimp only [XE, Function.comp_def]; rw [hu_T w])
    convert hXE using 1
    rw [hD1]; unfold YE; ring

theorem differentiableOn_XE {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane) :
    DifferentiableOn ℂ (XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))))
      (periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))ᶜ :=
  fun _ hz ↦ (hasDerivAt_ZE_and_XE hω₁ τ hz).2.differentiableAt.differentiableWithinAt

theorem differentiableOn_YE {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane) :
    DifferentiableOn ℂ (YE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))))
      (periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))ᶜ := by
  set U := (periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))ᶜ
  have hU_open : IsOpen U := (TruthMines.Core.AlgebraicGeometry.Hodge.isClosed_pairPeriodLattice
      (ω₁ : ℂ) (Complex.ofReal_ne_zero.mpr hω₁.ne') τ).isOpen_compl
  have hder : DifferentiableOn ℂ (deriv (XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))))) U :=
    (differentiableOn_XE hω₁ τ).deriv hU_open
  refine (hder.const_smul ((1 / 2 : ℂ))).congr fun z hz ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul, (hasDerivAt_ZE_and_XE hω₁ τ hz).2.deriv]
  ring

theorem hasDerivAt_YE {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane) {A B : ℂ}
    (hA : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = A)
    (hB : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = B)
    {z : ℂ} (hz : z ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (h2z : 2 * z ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))) :
    let q := cexp (2 * Real.pi * I * (τ : ℂ))
    YE ω₁ q z ≠ 0 ∧ HasDerivAt (YE ω₁ q) (3 * XE ω₁ q z ^ 2 + A) z := by
  dsimp only
  set q := cexp (2 * Real.pi * I * (τ : ℂ))
  have hq0 : 0 < ‖q‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
  have hq1 : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  have hu : ∀ m : ℤ, q ^ m * uParam ω₁ z ≠ 1 := fun m hm ↦
    hz ((TruthMines.Core.AlgebraicGeometry.Hodge.mem_pairPeriodLattice_iff_exp
      (Complex.ofReal_ne_zero.mpr hω₁.ne') (τ : ℂ) z).mpr ⟨m, hm⟩)
  have hu2 : ∀ m : ℤ, q ^ m * (uParam ω₁ z * uParam ω₁ z) ≠ 1 := by
    intro m hm
    apply h2z
    apply (TruthMines.Core.AlgebraicGeometry.Hodge.mem_pairPeriodLattice_iff_exp
      (Complex.ofReal_ne_zero.mpr hω₁.ne') (τ : ℂ) (2 * z)).mpr
    refine ⟨m, ?_⟩
    change q ^ m * uParam ω₁ (2 * z) = 1
    rw [two_mul, uParam_add hω₁]
    exact hm
  have hy_s_ne0 := (complex_tateZeta_tangent_slope hq0 hq1 (uParam_ne_zero ω₁ z) hu hu2).2
  have hYE_ne0 : YE ω₁ q z ≠ 0 :=
    mul_ne_zero (pow_ne_zero 3 (scaleLam_ne_zero hω₁)) hy_s_ne0
  have hU_open : IsOpen (periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))ᶜ :=
    (TruthMines.Core.AlgebraicGeometry.Hodge.isClosed_pairPeriodLattice
      (ω₁ : ℂ) (Complex.ofReal_ne_zero.mpr hω₁.ne') τ).isOpen_compl
  have hdY : DifferentiableAt ℂ (YE ω₁ q) z :=
    (differentiableOn_YE hω₁ τ).differentiableAt (hU_open.mem_nhds hz)
  have hdY_has : HasDerivAt (YE ω₁ q) (deriv (YE ω₁ q) z) z := hdY.hasDerivAt
  have hdX : HasDerivAt (XE ω₁ q) (2 * YE ω₁ q z) z := (hasDerivAt_ZE_and_XE hω₁ τ hz).2
  have hY2_lhs : HasDerivAt (fun w ↦ YE ω₁ q w ^ 2) (2 * YE ω₁ q z * deriv (YE ω₁ q) z) z := by
    have hcomp : HasDerivAt (fun w ↦ YE ω₁ q w ^ 2)
        (((2 : ℕ) : ℂ) * YE ω₁ q z ^ (2 - 1) * deriv (YE ω₁ q) z) z :=
      (hasDerivAt_pow 2 (YE ω₁ q z)).comp z hdY_has
    simpa using hcomp
  have hY2_rhs : HasDerivAt (fun w ↦ XE ω₁ q w ^ 3 + A * XE ω₁ q w + B)
      ((3 * XE ω₁ q z ^ 2 + A) * (2 * YE ω₁ q z)) z := by
    have h1 : HasDerivAt (fun w ↦ XE ω₁ q w ^ 3) (3 * XE ω₁ q z ^ 2 * (2 * YE ω₁ q z)) z := by
      have hcomp : HasDerivAt (fun w ↦ XE ω₁ q w ^ 3)
          (((3 : ℕ) : ℂ) * XE ω₁ q z ^ (3 - 1) * (2 * YE ω₁ q z)) z :=
        (hasDerivAt_pow 3 (XE ω₁ q z)).comp z hdX
      simpa using hcomp
    have h2 : HasDerivAt (fun w ↦ A * XE ω₁ q w) (A * (2 * YE ω₁ q z)) z :=
      hdX.const_mul A
    have h12 := (h1.add h2).add_const B
    convert h12 using 1; ring
  have hev_eq : (fun w ↦ YE ω₁ q w ^ 2) =ᶠ[𝓝 z]
      (fun w ↦ XE ω₁ q w ^ 3 + A * XE ω₁ q w + B) := by
    filter_upwards [hU_open.mem_nhds hz] with w hw
    exact YE_sq_eq_cubic hω₁ τ hA hB hw
  have hder_eq : 2 * YE ω₁ q z * deriv (YE ω₁ q) z =
      (3 * XE ω₁ q z ^ 2 + A) * (2 * YE ω₁ q z) :=
    (hY2_lhs.congr_of_eventuallyEq hev_eq.symm).unique hY2_rhs
  have h2YE_ne : 2 * YE ω₁ q z ≠ 0 := mul_ne_zero (by norm_num) hYE_ne0
  have hd_val : deriv (YE ω₁ q) z = 3 * XE ω₁ q z ^ 2 + A := by
    apply mul_left_cancel₀ h2YE_ne
    linear_combination hder_eq
  exact ⟨hYE_ne0, hd_val ▸ hdY_has⟩

/-- When `q = (q_r : ℂ)` (`|q_r| < 1`) is real and `x : ℝ`, both `XE ω₁ q x` and `YE ω₁ q x`
are real (`im = 0`). -/
theorem im_XE_and_YE_ofReal {ω₁ q_r : ℝ} (_hω₁ : 0 < ω₁) (hq_abs : |q_r| < 1) (x : ℝ) :
    (XE ω₁ (q_r : ℂ) (x : ℂ)).im = 0 ∧ (YE ω₁ (q_r : ℂ) (x : ℂ)).im = 0 := by
  have hq1 : ‖(q_r : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hq_abs
  set u := uParam ω₁ (x : ℂ)
  have hconj_u : starRingEnd ℂ u = u⁻¹ := by
    dsimp [u, uParam]
    rw [← Complex.exp_conj, ← Complex.exp_neg]
    congr 1
    simp [map_div₀, map_ofNat]
    ring
  have hconj_q : starRingEnd ℂ (q_r : ℂ) = (q_r : ℂ) := Complex.conj_ofReal q_r
  have hconj_XK : ∀ v : ℂ, starRingEnd ℂ (tateXKernel v) = tateXKernel (starRingEnd ℂ v) := by
    intro v; unfold tateXKernel; simp
  have hconj_YK : ∀ v : ℂ, starRingEnd ℂ (tateYKernel v) = tateYKernel (starRingEnd ℂ v) := by
    intro v; unfold tateYKernel; simp
  have hconj_s1 : starRingEnd ℂ (tateS 1 (q_r : ℂ)) = tateS 1 (q_r : ℂ) :=
    Complex.conj_eq_iff_im.mpr (im_tateS_ofReal hq_abs 1)
  have hconj_x : starRingEnd ℂ (tateShortX u (q_r : ℂ)) = tateShortX u (q_r : ℂ) := by
    have h1 : starRingEnd ℂ (tateShortX u (q_r : ℂ)) = tateShortX (u⁻¹) (q_r : ℂ) := by
      unfold tateShortX
      rw [tateX_eq_series u (q_r : ℂ), tateX_eq_series (u⁻¹) (q_r : ℂ)]
      simp only [map_add, map_sub, map_mul, map_div₀, map_ofNat, map_one, map_pow, map_inv₀,
        hconj_s1, hconj_XK, hconj_q, hconj_u, Complex.conj_tsum]
    rw [h1, tateShortX_inv]
  have hconj_y : starRingEnd ℂ (tateShortY u (q_r : ℂ)) = -tateShortY u (q_r : ℂ) := by
    have h1 : starRingEnd ℂ (tateShortY u (q_r : ℂ)) = tateShortY (u⁻¹) (q_r : ℂ) := by
      unfold tateShortY tateY tateX bilateralTateSum
      simp only [map_add, map_sub, map_mul, map_div₀, map_ofNat, map_pow, map_inv₀,
        hconj_s1, hconj_YK, hconj_XK, hconj_q, hconj_u, Complex.conj_tsum, inv_inv]
    rw [h1, complex_tateShortY_inv hq1]
  have hconj_lam : starRingEnd ℂ (scaleLam ω₁) = -scaleLam ω₁ := by
    unfold scaleLam; simp [map_div₀, map_ofNat]; ring
  constructor
  · apply Complex.conj_eq_iff_im.mp
    unfold XE
    rw [map_mul, map_pow, hconj_lam, hconj_x]
    ring
  · apply Complex.conj_eq_iff_im.mp
    unfold YE
    rw [map_mul, map_pow, hconj_lam, hconj_y]
    ring

/-- The scaled odd coordinate vanishes at every half-period, by parity and periodicity. -/
theorem YE_eq_zero_of_two_mul_mem_periodLattice {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    {w : ℂ} (h2 : 2 * w ∈ TruthMines.Core.AlgebraicGeometry.Hodge.pairPeriodLattice (ω₁ : ℂ) ((ω₁ : ℂ) * (τ : ℂ))) :
    YE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) w = 0 := by
  let q := cexp (2 * Real.pi * I * (τ : ℂ))
  have hq1 : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  have hneg : YE ω₁ q (-w) = YE ω₁ q w := by
    have heq : w = -w + 2 * w := by ring
    conv_rhs => rw [heq]
    exact (YE_add_period hω₁ τ (-w) h2).symm
  rw [YE_neg ω₁ hq1] at hneg
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
  rw [mul_zero, two_mul]
  exact add_eq_zero_iff_eq_neg.mpr hneg.symm

end TruthMines.Core.NumberTheory.EllipticArithmetic.TateCurve

end
