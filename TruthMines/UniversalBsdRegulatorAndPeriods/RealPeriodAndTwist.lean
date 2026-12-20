module

public import TruthMines.MultiplicativeBsdRegulator.ArchimedeanHeightAndPeriods
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Archimedean Néron Real Period and Complete Real-`q` Uniformization (`j ∈ ℚ`)

Develops the archimedean period layer for arbitrary elliptic curves `W : WeierstrassCurve ℚ`
(`[W.IsElliptic]`):

* `realPeriod W`: the real Néron-differential period `Ω_W = ∫_{W(ℝ)} |dx / (2y + a₁x + a₃)|`,
  defined canonically via completion of the square `(2y + a₁x + a₃)² = 4x³ + b₂x² + 2b₄x + b₆` as
  the Lebesgue set integral of `2 / √(4x³ + b₂x² + 2b₄x + b₆)` over
  `{x ∈ ℝ | 0 < 4x³ + b₂x² + 2b₄x + b₆}` (matching the Strong-BSD / Bloch–Kato archimedean period
  `Ω_{E/ℚ}` when `W` is a global minimal Weierstrass model).
* `realPeriod_variableChange`: exact scaling `realPeriod (C • W) = |((C.u : ℚ) : ℝ)| * realPeriod W`
  under any `C : VariableChange ℚ`.
* `exists_real_tate_uniformization_params_all`: removes the `A ≠ 0` and `B ≠ 0` (`j ∉ {0, 1728}`)
  restrictions from `exists_real_tate_uniformization_params`, establishing real-`q` Tate period
  parameters `(τ, q_r, ω₁)` for **every** integral short Weierstrass elliptic curve
  `y² = x³ + A x + B` (`4 A³ + 27 B² ≠ 0`, including CM curves with `j = 0` and `j = 1728`).
* `realPeriod_shortIntegral_eq_mul_omega1`: exact evaluation
  `realPeriod (shortWeierstrassCurve (A : ℚ) (B : ℚ)) = (if 4 * A ^ 3 + 27 * B ^ 2 < 0 then 2 else 1) * ω₁`.
* `exists_positive_quadratic_twist_nonTorsion`: constructs for every integral short Weierstrass
  curve `y² = x³ + A x + B` a positive odd integer `D > 0` such that the quadratic twist
  `E_D : y² = x³ + A D² x + B D³` carries an explicit non-torsion rational point of `shortDen = 2`
  (supplying the auxiliary punctured-cover basepoint in `exists_compatible_torsion_tower_and_det_ellLvl`).
-/

@[expose] public section

noncomputable section

open Filter Topology MeasureTheory WeierstrassCurve WeierstrassCurve.Affine Complex
open UpperHalfPlane hiding I
open ModularForm EisensteinSeries SlashInvariantForm SlashInvariantFormClass
open scoped Real Topology Matrix ModularGroup MatrixGroups ModularForm
open TruthMines.MultiplicativeBsdRegulator

namespace TruthMines.UniversalBsdRegulatorAndPeriods

/-! ## Section 1: Canonical Real Néron Period `Ω_W` and Weierstrass `VariableChange` Scaling -/

/-- The completed-square real cubic polynomial `P_W(x) = 4 x³ + b₂ x² + 2 b₄ x + b₆` associated
to a rational Weierstrass curve `W : WeierstrassCurve ℚ`, satisfying
`(2 y + a₁ x + a₃)² = P_W(x)` on `W(ℝ)`. -/
def realCubic (W : WeierstrassCurve ℚ) (x : ℝ) : ℝ :=
  4 * x ^ 3 + (W.b₂ : ℝ) * x ^ 2 + 2 * (W.b₄ : ℝ) * x + (W.b₆ : ℝ)

/-- Positive real locus `{x ∈ ℝ | 0 < 4 x³ + b₂ x² + 2 b₄ x + b₆}` over which `W(ℝ)` is a `2`-to-`1`
cover above the `x`-line. -/
def realPosLocus (W : WeierstrassCurve ℚ) : Set ℝ :=
  {x : ℝ | 0 < realCubic W x}

/-- **Archimedean Néron Real Period `Ω_W = ∫_{W(ℝ)} |ω_W|`**:
Defined canonically as the Lebesgue integral of `2 / √(4 x³ + b₂ x² + 2 b₄ x + b₆)` over
`{x ∈ ℝ | 0 < 4 x³ + b₂ x² + 2 b₄ x + b₆}`. When `W` is a global minimal Weierstrass model over `ℤ`,
`realPeriod W` equals the classical Birch–Swinnerton-Dyer / Bloch–Kato real period `Ω_{W/ℚ}`
(including the connected-component factor `[W(ℝ) : W(ℝ)⁰] ∈ {1, 2}`). -/
def realPeriod (W : WeierstrassCurve ℚ) : ℝ :=
  ∫ x in realPosLocus W, 2 / Real.sqrt (realCubic W x)

theorem continuous_realCubic (W : WeierstrassCurve ℚ) : Continuous (realCubic W) := by
  unfold realCubic
  fun_prop

theorem measurableSet_realPosLocus (W : WeierstrassCurve ℚ) :
    MeasurableSet (realPosLocus W) :=
  (isOpen_lt continuous_const (continuous_realCubic W)).measurableSet

theorem realCubic_comp_variableChange (C : VariableChange ℚ) (W : WeierstrassCurve ℚ) (x' : ℝ) :
    realCubic W (((C.u : ℚ) : ℝ) ^ 2 * x' + (C.r : ℝ)) =
      ((C.u : ℚ) : ℝ) ^ 6 * realCubic (C • W) x' := by
  unfold realCubic
  rw [WeierstrassCurve.variableChange_b₂, WeierstrassCurve.variableChange_b₄,
    WeierstrassCurve.variableChange_b₆]
  have hu : ((C.u : ℚ) : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr C.u.ne_zero
  push_cast
  field_simp [hu]
  ring

/-- **Exact Scaling of `realPeriod` Under Rational Weierstrass Variable Changes**:
For every `C : VariableChange ℚ` and `W : WeierstrassCurve ℚ`,
`realPeriod (C • W) = |((C.u : ℚ) : ℝ)| * realPeriod W`. -/
theorem realPeriod_variableChange (C : VariableChange ℚ) (W : WeierstrassCurve ℚ) :
    realPeriod (C • W) = |((C.u : ℚ) : ℝ)| * realPeriod W := by
  set u_r : ℝ := ((C.u : ℚ) : ℝ)
  set r_r : ℝ := (C.r : ℝ)
  have hu_ne : u_r ≠ 0 := Rat.cast_ne_zero.mpr C.u.ne_zero
  have hu2_pos : 0 < u_r ^ 2 := sq_pos_of_ne_zero hu_ne
  have hu6_pos : 0 < u_r ^ 6 := Even.pow_pos (by decide) hu_ne
  let f : ℝ → ℝ := fun x' ↦ u_r ^ 2 * x' + r_r
  have hf_inj : Set.InjOn f (realPosLocus (C • W)) := by
    intro x₁ _ x₂ _ h
    dsimp [f] at h
    exact mul_left_cancel₀ hu2_pos.ne' (by linarith)
  have hf_deriv : ∀ x' ∈ realPosLocus (C • W),
      HasDerivWithinAt f (u_r ^ 2) (realPosLocus (C • W)) x' := by
    intro x' _
    have hd : HasDerivAt f (u_r ^ 2 * 1 + 0) x' :=
      ((hasDerivAt_id x').const_mul (u_r ^ 2)).add (hasDerivAt_const x' r_r)
    rw [mul_one, add_zero] at hd
    exact hd.hasDerivWithinAt
  have himg : f '' realPosLocus (C • W) = realPosLocus W := by
    ext x
    constructor
    · rintro ⟨x', hx', rfl⟩
      change 0 < realCubic W (f x')
      dsimp [f]
      rw [realCubic_comp_variableChange]
      exact mul_pos hu6_pos hx'
    · intro hx
      refine ⟨(x - r_r) / u_r ^ 2, ?_, ?_⟩
      · change 0 < realCubic (C • W) ((x - r_r) / u_r ^ 2)
        have hfx : f ((x - r_r) / u_r ^ 2) = x := by
          dsimp [f]; field_simp [hu2_pos.ne']; ring
        have hcub := realCubic_comp_variableChange C W ((x - r_r) / u_r ^ 2)
        change realCubic W (f ((x - r_r) / u_r ^ 2)) = _ at hcub
        rw [hfx] at hcub
        have hpos : 0 < u_r ^ 6 * realCubic (C • W) ((x - r_r) / u_r ^ 2) := hcub ▸ hx
        exact pos_of_mul_pos_right hpos hu6_pos.le
      · dsimp [f]; field_simp [hu2_pos.ne']; ring
  have hchg : realPeriod W =
      ∫ x' in realPosLocus (C • W), |u_r ^ 2| • (2 / Real.sqrt (realCubic W (f x'))) := by
    unfold realPeriod
    rw [← himg]
    exact MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      (measurableSet_realPosLocus (C • W)) hf_deriv hf_inj
      (fun x ↦ 2 / Real.sqrt (realCubic W x))
  have hsqrt_u6 : Real.sqrt (u_r ^ 6) = |u_r| * u_r ^ 2 := by
    have h6 : u_r ^ 6 = (|u_r| * u_r ^ 2) ^ 2 := by
      calc u_r ^ 6 = u_r ^ 2 * (u_r ^ 2) ^ 2 := by ring
        _ = |u_r| ^ 2 * (u_r ^ 2) ^ 2 := by rw [sq_abs]
        _ = (|u_r| * u_r ^ 2) ^ 2 := by ring
    rw [h6, Real.sqrt_sq (mul_nonneg (abs_nonneg u_r) (sq_nonneg u_r))]
  have hint_eq :
      (∫ x' in realPosLocus (C • W), |u_r ^ 2| • (2 / Real.sqrt (realCubic W (f x')))) =
        |u_r|⁻¹ * realPeriod (C • W) := by
    unfold realPeriod
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun (measurableSet_realPosLocus (C • W)) fun x' hx' ↦ ?_
    rw [smul_eq_mul]
    dsimp [f]
    rw [abs_of_pos hu2_pos, realCubic_comp_variableChange,
      Real.sqrt_mul hu6_pos.le, hsqrt_u6]
    have habs_ne : |u_r| ≠ 0 := abs_ne_zero.mpr hu_ne
    have hsq_ne : Real.sqrt (realCubic (C • W) x') ≠ 0 :=
      (Real.sqrt_pos.mpr hx').ne'
    field_simp [habs_ne, hu2_pos.ne', hsq_ne]
  rw [hchg, hint_eq, ← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr hu_ne), one_mul]

/-! ## Section 2: Complete Real-`q` Tate Period Existence for All `A, B ∈ ℤ` (`4 A³ + 27 B² ≠ 0`) -/

/-- Order-`3` element `M₃ = !![0, -1; 1, -1] ∈ SL(2, ℤ)` fixing `1/2 + i √3 / 2`. -/
def orderThreeSL2 : SL(2, ℤ) :=
  ⟨!![0, -1; 1, -1], by decide⟩

theorem orderThreeSL2_fix_rho :
    orderThreeSL2 • tauNegRay (Real.sqrt 3 / 2) (by positivity) =
      tauNegRay (Real.sqrt 3 / 2) (by positivity) := by
  set tPos : ℝ := Real.sqrt 3 / 2
  ext
  rw [UpperHalfPlane.specialLinearGroup_apply]
  have ha : (orderThreeSL2.1 0 0 : ℝ) = 0 := by simp [orderThreeSL2]
  have hb : (orderThreeSL2.1 0 1 : ℝ) = -1 := by simp [orderThreeSL2]
  have hc : (orderThreeSL2.1 1 0 : ℝ) = 1 := by simp [orderThreeSL2]
  have hd : (orderThreeSL2.1 1 1 : ℝ) = -1 := by simp [orderThreeSL2]
  change (((orderThreeSL2.1 0 0 : ℝ) : ℂ) * ((1 / 2 : ℂ) + I * (tPos : ℂ)) +
      ((orderThreeSL2.1 0 1 : ℝ) : ℂ)) /
    (((orderThreeSL2.1 1 0 : ℝ) : ℂ) * ((1 / 2 : ℂ) + I * (tPos : ℂ)) +
      ((orderThreeSL2.1 1 1 : ℝ) : ℂ)) =
    (1 / 2 : ℂ) + I * (tPos : ℂ)
  rw [ha, hb, hc, hd]
  have hsq3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    have hr : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    exact_mod_cast hr
  have ht_sq : (tPos : ℂ) ^ 2 = (3 / 4 : ℂ) := by
    dsimp [tPos]
    push_cast
    rw [div_pow, hsq3]
    norm_num
  have htPos_pos : 0 < tPos := by dsimp [tPos]; positivity
  have hden : ((1 : ℝ) : ℂ) * ((1 / 2 : ℂ) + I * (tPos : ℂ)) + ((-1 : ℝ) : ℂ) ≠ 0 := by
    have hsimp : ((1 : ℝ) : ℂ) * ((1 / 2 : ℂ) + I * (tPos : ℂ)) + ((-1 : ℝ) : ℂ) =
        (-1 / 2 : ℂ) + I * (tPos : ℂ) := by push_cast; ring
    rw [hsimp]
    intro h0
    have him := congrArg Complex.im h0
    simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.zero_im] at him
    norm_num at him
    linarith
  rw [div_eq_iff hden]
  push_cast
  calc 0 * ((1 / 2 : ℂ) + I * (tPos : ℂ)) + -1
      = (-1 / 4 : ℂ) - (3 / 4 : ℂ) := by norm_num
    _ = (-1 / 4 : ℂ) - (tPos : ℂ) ^ 2 := by rw [ht_sq]
    _ = (-1 / 4 : ℂ) + (I ^ 2) * (tPos : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
    _ = ((1 / 2 : ℂ) + I * (tPos : ℂ)) * (1 * ((1 / 2 : ℂ) + I * (tPos : ℂ)) + -1) := by ring

/-- **Unrestricted Real-`q` Tate Period Existence (`j ∈ ℚ` arbitrary, including `j = 0, 1728`)**:
For **every** `A, B : ℤ` with `4 A³ + 27 B² ≠ 0` (including `A = 0` and `B = 0`), there exist
`τ : ℍ`, `q_r : ℝ` (`0 < |q_r| < 1`, `cexp (2 π i τ) = q_r`), and `ω₁ : ℝ` (`0 < ω₁`) such that
for `λ = 2 π i / ω₁`,
`λ ^ 4 * tateShortA (q_r : ℂ) = (A : ℂ)` and `λ ^ 6 * tateShortB (q_r : ℂ) = (B : ℂ)`. -/
theorem exists_real_tate_uniformization_params_all (A B : ℤ)
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    ∃ (τ : ℍ) (q_r ω₁ : ℝ),
      0 < |q_r| ∧ |q_r| < 1 ∧ 0 < ω₁ ∧
      cexp (2 * Real.pi * I * (τ : ℂ)) = (q_r : ℂ) ∧
      ((2 * Real.pi * I / (ω₁ : ℂ)) ^ 4) * tateShortA (q_r : ℂ) = (A : ℂ) ∧
      ((2 * Real.pi * I / (ω₁ : ℂ)) ^ 6) * tateShortB (q_r : ℂ) = (B : ℂ) := by
  by_cases hA : A = 0
  · -- `A = 0` (`j = 0`, `B ≠ 0`): use `τPos = 1/2 + i √3/2` and `τNeg = 1/2 + i/(2√3)` on `tauNegRay`.
    have hB : B ≠ 0 := by
      intro hB0; apply hΔ; rw [hA, hB0]; norm_num
    have hB_r : (B : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hB
    let tPos : ℝ := Real.sqrt 3 / 2
    have htPos : 0 < tPos := by dsimp [tPos]; positivity
    let τPos : ℍ := tauNegRay tPos htPos
    let tNeg : ℝ := (4 * tPos)⁻¹
    have htNeg : 0 < tNeg := inv_pos.mpr (by positivity)
    let τNeg : ℍ := tauNegRay tNeg htNeg
    have hslash : ∀ {k : ℤ} (F : ModularForm 𝒮ℒ k) (γ : SL(2, ℤ)) (z : ℍ),
        F (γ • z) = ((γ 1 0 : ℂ) * (z : ℂ) + (γ 1 1 : ℂ)) ^ k * F z :=
      fun F γ z ↦ (slash_action_eq'_iff _ (⇑F) γ z).mp (congrFun (F.slash_action_eq' _ ⟨γ, rfl⟩) z)
    have hE4_pos0 : E₄ τPos = 0 := by
      have he := hslash E₄ orderThreeSL2 τPos
      rw [show orderThreeSL2 • τPos = τPos from orderThreeSL2_fix_rho] at he
      have hc : (orderThreeSL2 1 0 : ℂ) = 1 := by simp [orderThreeSL2]
      have hd : (orderThreeSL2 1 1 : ℂ) = -1 := by simp [orderThreeSL2]
      rw [hc, hd] at he
      set w : ℂ := 1 * (τPos : ℂ) + (-1 : ℂ)
      have hw_val : w = (-1 / 2 : ℂ) + I * (tPos : ℂ) := by
        dsimp [w, τPos, tauNegRay]; ring
      have hsq3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
        have hr : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        exact_mod_cast hr
      have ht_sq : (tPos : ℂ) ^ 2 = (3 / 4 : ℂ) := by
        dsimp [tPos]; push_cast; rw [div_pow, hsq3]; norm_num
      have hw3 : w ^ 3 = 1 := by
        rw [hw_val]
        calc ((-1 / 2 : ℂ) + I * (tPos : ℂ)) ^ 3
            = -1 / 8 + (3 / 4 : ℂ) * I * (tPos : ℂ) -
                (3 / 2 : ℂ) * (I ^ 2) * (tPos : ℂ) ^ 2 +
                (I ^ 2) * I * ((tPos : ℂ) ^ 2 * (tPos : ℂ)) := by ring
          _ = 1 := by rw [Complex.I_sq, ht_sq]; ring
      have hw4 : w ^ (4 : ℤ) = w := by
        rw [zpow_ofNat]
        calc w ^ 4 = w ^ 3 * w := by ring
          _ = w := by rw [hw3, one_mul]
      rw [hw4] at he
      have hw_ne1 : w - 1 ≠ 0 := by
        intro h0
        have hre := congrArg Complex.re h0
        rw [hw_val] at hre
        simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.one_re] at hre
        norm_num at hre
      have hmul0 : (w - 1) * E₄ τPos = 0 := by linear_combination -he
      exact (mul_eq_zero.mp hmul0).resolve_left hw_ne1
    have hM2 := halfLineSL2_tauNegRay tPos htPos
    have hE4_neg0 : E₄ τNeg = 0 := by
      have he := hslash E₄ halfLineSL2 τPos
      rw [hM2, hE4_pos0, mul_zero] at he
      exact he
    have hE6_neg_rel : (E₆ τNeg).re = -64 * tPos ^ 6 * (E₆ τPos).re := by
      have he := hslash E₆ halfLineSL2 τPos
      rw [hM2] at he
      have hc : (halfLineSL2 1 0 : ℂ) = 2 := by simp [halfLineSL2]
      have hd : (halfLineSL2 1 1 : ℂ) = -1 := by simp [halfLineSL2]
      have hlin : (halfLineSL2 1 0 : ℂ) * (τPos : ℂ) + (halfLineSL2 1 1 : ℂ) = 2 * I * (tPos : ℂ) := by
        rw [hc, hd]; change (2 : ℂ) * ((1 / 2 : ℂ) + I * (tPos : ℂ)) + (-1 : ℂ) = 2 * I * (tPos : ℂ); ring
      rw [hlin] at he
      have hp6 : (2 * I * (tPos : ℂ)) ^ (6 : ℤ) = ((-64 * tPos ^ 6 : ℝ) : ℂ) := by
        rw [zpow_ofNat]; push_cast
        have hI6 : I ^ 6 = -1 := by
          calc I ^ 6 = I ^ 4 * I ^ 2 := by ring
            _ = -1 := by rw [Complex.I_pow_four, Complex.I_sq]; ring
        linear_combination (64 : ℂ) * (tPos : ℂ) ^ 6 * hI6
      rw [hp6] at he
      have hq_abs : ∀ {t : ℝ}, 0 < t → |-Real.exp (-2 * Real.pi * t)| < 1 ∧
          -Real.exp (-2 * Real.pi * t) ≠ 0 := by
        intro t ht
        rw [abs_neg, abs_of_pos (Real.exp_pos _)]
        exact ⟨Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos]),
          neg_ne_zero.mpr (Real.exp_ne_zero _)⟩
      obtain ⟨_, hE6_re, _, _, _, _⟩ := real_E4_E6_discriminant_of_real_q τPos
        (cexp_tauNegRay tPos htPos) (hq_abs htPos).1 (hq_abs htPos).2
      rw [hE6_re] at he
      have he_cast : E₆ τNeg = (((-64 * tPos ^ 6 * (E₆ τPos).re : ℝ)) : ℂ) := by
        rw [he]; norm_cast
      exact Complex.ofReal_injective ((real_E4_E6_discriminant_of_real_q τNeg
        (cexp_tauNegRay tNeg htNeg) (hq_abs htNeg).1 (hq_abs htNeg).2).2.1.symm.trans he_cast)
    have hq_neg_props : ∀ {t : ℝ} (ht : 0 < t),
        0 < |-Real.exp (-2 * Real.pi * t)| ∧ |-Real.exp (-2 * Real.pi * t)| < 1 ∧
        -Real.exp (-2 * Real.pi * t) < 0 := by
      intro t ht
      rw [abs_neg, abs_of_pos (Real.exp_pos _)]
      exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos]),
        neg_lt_zero.mpr (Real.exp_pos _)⟩
    have hE6_pos_ne0 : (E₆ τPos).re ≠ 0 := by
      obtain ⟨_, _, hΔ_re, hΔ_rel, _, _⟩ := real_E4_E6_discriminant_of_real_q τPos
        (cexp_tauNegRay tPos htPos) (hq_neg_props htPos).2.1 (hq_neg_props htPos).2.2.ne
      intro h0
      have hE4_re0 : (E₄ τPos).re = 0 := by rw [hE4_pos0]; simp
      rw [hE4_re0, h0] at hΔ_rel
      norm_num at hΔ_rel
      apply ModularForm.discriminant_ne_zero τPos
      rw [hΔ_re, hΔ_rel, Complex.ofReal_zero]
    have hex_τ : ∃ (τ : ℍ) (q_r : ℝ),
        0 < |q_r| ∧ |q_r| < 1 ∧ cexp (2 * Real.pi * I * (τ : ℂ)) = (q_r : ℂ) ∧
        E₄ τ = 0 ∧ 0 < -(E₆ τ).re * (B : ℝ) := by
      rcases lt_or_gt_of_ne (mul_ne_zero (neg_ne_zero.mpr hE6_pos_ne0) hB_r) with hneg | hpos
      · refine ⟨τNeg, -Real.exp (-2 * Real.pi * tNeg), (hq_neg_props htNeg).1, (hq_neg_props htNeg).2.1,
          cexp_tauNegRay tNeg htNeg, hE4_neg0, ?_⟩
        rw [hE6_neg_rel]
        have ht6 : 0 < 64 * tPos ^ 6 := by positivity
        nlinarith
      · exact ⟨τPos, -Real.exp (-2 * Real.pi * tPos), (hq_neg_props htPos).1, (hq_neg_props htPos).2.1,
          cexp_tauNegRay tPos htPos, hE4_pos0, hpos⟩
    obtain ⟨τ, q_r, hq0, hq1, hq_eq, hE4_0, hE6B_pos⟩ := hex_τ
    obtain ⟨_, hE6_re, _, _, _, _⟩ :=
      real_E4_E6_discriminant_of_real_q τ hq_eq hq1 (abs_pos.mp hq0)
    have hratio_pos : 0 < -(E₆ τ).re / (864 * (B : ℝ)) := by
      have h1 : 0 < (-(E₆ τ).re * (B : ℝ)) / (864 * (B : ℝ) ^ 2) :=
        div_pos hE6B_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hB_r))
      convert h1 using 1; field_simp [hB_r]
    set r₀ : ℝ := (-(E₆ τ).re / (864 * (B : ℝ))) ^ ((1 / 6 : ℝ))
    have hr₀_pos : 0 < r₀ := Real.rpow_pos_of_pos hratio_pos _
    have hr₀_pow6 : r₀ ^ 6 = -(E₆ τ).re / (864 * (B : ℝ)) := by
      dsimp [r₀]; rw [← Real.rpow_natCast, ← Real.rpow_mul hratio_pos.le]; norm_num
    set ω₁ : ℝ := 2 * Real.pi * r₀
    have hω₁_pos : 0 < ω₁ := mul_pos (mul_pos two_pos Real.pi_pos) hr₀_pos
    have hlam_base : 2 * (Real.pi : ℂ) * I / (ω₁ : ℂ) = I / (r₀ : ℂ) := by
      dsimp [ω₁]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hr0c : (r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₀_pos.ne'
      push_cast; field_simp [hpi, hr0c]
    refine ⟨τ, q_r, ω₁, hq0, hq1, hω₁_pos, hq_eq, ?_, ?_⟩
    · rw [← hq_eq, (E4_eq_tateE4_and_tateShortA τ).2, hE4_0, hA]; simp
    · rw [← hq_eq, (E6_eq_tateE6_and_tateShortB τ).2, hE6_re]
      have hlam6 : (2 * (Real.pi : ℂ) * I / (ω₁ : ℂ)) ^ 6 = ((-(r₀ ^ 6)⁻¹ : ℝ) : ℂ) := by
        rw [hlam_base, div_pow]
        have hI6 : I ^ 6 = -1 := by
          calc I ^ 6 = I ^ 4 * I ^ 2 := by ring
            _ = -1 := by rw [Complex.I_pow_four, Complex.I_sq]; ring
        rw [hI6]; push_cast; ring
      rw [hlam6]
      have hE6_ne0 : (E₆ τ).re ≠ 0 := fun h0 ↦ by simp [h0] at hE6B_pos
      have hB_calc : (-(r₀ ^ 6)⁻¹ : ℝ) * ((E₆ τ).re / 864) = (B : ℝ) := by
        rw [hr₀_pow6]; field_simp [hB_r, hE6_ne0]
      have hc : ((-(r₀ ^ 6)⁻¹ : ℝ) : ℂ) * (((E₆ τ).re : ℂ) / 864) =
          (((-(r₀ ^ 6)⁻¹ : ℝ) * ((E₆ τ).re / 864) : ℝ) : ℂ) := by push_cast; ring
      rw [hc, hB_calc]; norm_cast
  · by_cases hB : B = 0
    · -- `B = 0` (`j = 1728`, `A ≠ 0`): use `tauPosRay 1` (`A < 0`) or `tauNegRay (1/2)` (`A > 0`).
      have hA_r : (A : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hA
      have hslash : ∀ {k : ℤ} (F : ModularForm 𝒮ℒ k) (γ : SL(2, ℤ)) (z : ℍ),
          F (γ • z) = ((γ 1 0 : ℂ) * (z : ℂ) + (γ 1 1 : ℂ)) ^ k * F z :=
        fun F γ z ↦ (slash_action_eq'_iff _ (⇑F) γ z).mp (congrFun (F.slash_action_eq' _ ⟨γ, rfl⟩) z)
      have hI6 : I ^ (6 : ℤ) = -1 := by
        rw [zpow_ofNat]
        calc I ^ 6 = I ^ 4 * I ^ 2 := by ring
          _ = -1 := by rw [Complex.I_pow_four, Complex.I_sq]; ring
      have hex_τ : ∃ (τ : ℍ) (q_r : ℝ),
          0 < |q_r| ∧ |q_r| < 1 ∧ cexp (2 * Real.pi * I * (τ : ℂ)) = (q_r : ℂ) ∧
          E₆ τ = 0 ∧ 0 < -(E₄ τ).re * (A : ℝ) := by
        rcases lt_or_gt_of_ne hA_r with hA_lt | hA_gt
        · let τ₁ : ℍ := tauPosRay 1 zero_lt_one
          let q₁ : ℝ := Real.exp (-2 * Real.pi * 1)
          have hq₁_pos : 0 < q₁ := Real.exp_pos _
          have hq₁_lt1 : |q₁| < 1 := by
            rw [abs_of_pos hq₁_pos]
            exact Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
          have hE6_1 : E₆ τ₁ = 0 := by
            have he := hslash E₆ ModularGroup.S τ₁
            have hS1 : ModularGroup.S • τ₁ = τ₁ := by
              have hs := modular_S_tauPosRay 1 zero_lt_one
              have hinv : tauPosRay (1 : ℝ)⁻¹ (inv_pos.mpr zero_lt_one) = τ₁ := by
                ext; simp [τ₁, tauPosRay]
              exact hs.trans hinv
            rw [hS1] at he
            have hlin : (ModularGroup.S 1 0 : ℂ) * (τ₁ : ℂ) + (ModularGroup.S 1 1 : ℂ) = I := by
              simp [ModularGroup.S, τ₁, tauPosRay]
            rw [hlin, hI6] at he
            linear_combination (1 / 2 : ℂ) * he
          obtain ⟨_, _, _, hΔ_rel, hΔ_pos, _⟩ := real_E4_E6_discriminant_of_real_q τ₁
            (cexp_tauPosRay 1 zero_lt_one) hq₁_lt1 hq₁_pos.ne'
          have hE6_re0 : (E₆ τ₁).re = 0 := by rw [hE6_1]; simp
          have hΔ1_pos : 0 < (ModularForm.discriminant τ₁).re := hΔ_pos hq₁_pos
          rw [hE6_re0] at hΔ_rel
          have hcube_pos : 0 < (E₄ τ₁).re ^ 3 := by linarith
          have hE4_pos : 0 < (E₄ τ₁).re := by
            by_contra hnot
            have hle : (E₄ τ₁).re ≤ 0 := not_lt.mp hnot
            have : (E₄ τ₁).re ^ 3 ≤ 0 := Odd.pow_nonpos (by decide) hle
            linarith
          exact ⟨τ₁, q₁, by rwa [abs_of_pos hq₁_pos], hq₁_lt1, cexp_tauPosRay 1 zero_lt_one,
            hE6_1, by nlinarith⟩
        · let τ₂ : ℍ := tauNegRay (1 / 2) (by norm_num)
          let q₂ : ℝ := -Real.exp (-2 * Real.pi * (1 / 2))
          have hq₂_neg : q₂ < 0 := neg_lt_zero.mpr (Real.exp_pos _)
          have hq₂_abs0 : 0 < |q₂| := abs_pos.mpr hq₂_neg.ne
          have hq₂_lt1 : |q₂| < 1 := by
            dsimp [q₂]; rw [abs_neg, abs_of_pos (Real.exp_pos _)]
            exact Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
          have hE6_2 : E₆ τ₂ = 0 := by
            have he := hslash E₆ halfLineSL2 τ₂
            have hM2 : halfLineSL2 • τ₂ = τ₂ := by
              have hm := halfLineSL2_tauNegRay (1 / 2) (by norm_num)
              have hsame : tauNegRay ((4 * (1 / 2 : ℝ))⁻¹) (by positivity) = τ₂ := by
                ext; change (1 / 2 : ℂ) + I * ((((4 * (1 / 2 : ℝ))⁻¹) : ℝ) : ℂ) =
                  (1 / 2 : ℂ) + I * (((1 / 2 : ℝ) : ℝ) : ℂ)
                norm_num
              exact hm.trans hsame
            rw [hM2] at he
            have hc : (halfLineSL2 1 0 : ℂ) = 2 := by simp [halfLineSL2]
            have hd : (halfLineSL2 1 1 : ℂ) = -1 := by simp [halfLineSL2]
            have hτ₂_coe : (τ₂ : ℂ) = (1 / 2 : ℂ) + I * (((1 / 2 : ℝ) : ℝ) : ℂ) := rfl
            have hlin : (halfLineSL2 1 0 : ℂ) * (τ₂ : ℂ) + (halfLineSL2 1 1 : ℂ) = I := by
              rw [hc, hd, hτ₂_coe]; push_cast; ring
            rw [hlin, hI6] at he
            linear_combination (1 / 2 : ℂ) * he
          obtain ⟨_, _, _, hΔ_rel, _, hΔ_neg⟩ := real_E4_E6_discriminant_of_real_q τ₂
            (cexp_tauNegRay (1 / 2) (by norm_num)) hq₂_lt1 hq₂_neg.ne
          have hE6_re0 : (E₆ τ₂).re = 0 := by rw [hE6_2]; simp
          have hΔ2_neg : (ModularForm.discriminant τ₂).re < 0 := hΔ_neg hq₂_neg
          rw [hE6_re0] at hΔ_rel
          have hcube_neg : (E₄ τ₂).re ^ 3 < 0 := by linarith
          have hE4_neg : (E₄ τ₂).re < 0 := by
            by_contra hnot
            have hge : 0 ≤ (E₄ τ₂).re := not_lt.mp hnot
            have : 0 ≤ (E₄ τ₂).re ^ 3 := pow_nonneg hge 3
            linarith
          exact ⟨τ₂, q₂, hq₂_abs0, hq₂_lt1, cexp_tauNegRay (1 / 2) (by norm_num),
            hE6_2, by nlinarith⟩
      obtain ⟨τ, q_r, hq0, hq1, hq_eq, hE6_0, hE4A_pos⟩ := hex_τ
      obtain ⟨hE4_re, _, _, _, _, _⟩ :=
        real_E4_E6_discriminant_of_real_q τ hq_eq hq1 (abs_pos.mp hq0)
      have hratio_pos : 0 < -(E₄ τ).re / (48 * (A : ℝ)) := by
        have h1 : 0 < (-(E₄ τ).re * (A : ℝ)) / (48 * (A : ℝ) ^ 2) :=
          div_pos hE4A_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hA_r))
        convert h1 using 1; field_simp [hA_r]
      set r₀ : ℝ := (-(E₄ τ).re / (48 * (A : ℝ))) ^ ((1 / 4 : ℝ))
      have hr₀_pos : 0 < r₀ := Real.rpow_pos_of_pos hratio_pos _
      have hr₀_pow4 : r₀ ^ 4 = -(E₄ τ).re / (48 * (A : ℝ)) := by
        dsimp [r₀]; rw [← Real.rpow_natCast, ← Real.rpow_mul hratio_pos.le]; norm_num
      set ω₁ : ℝ := 2 * Real.pi * r₀
      have hω₁_pos : 0 < ω₁ := mul_pos (mul_pos two_pos Real.pi_pos) hr₀_pos
      have hlam_base : 2 * (Real.pi : ℂ) * I / (ω₁ : ℂ) = I / (r₀ : ℂ) := by
        dsimp [ω₁]
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        have hr0c : (r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₀_pos.ne'
        push_cast; field_simp [hpi, hr0c]
      refine ⟨τ, q_r, ω₁, hq0, hq1, hω₁_pos, hq_eq, ?_, ?_⟩
      · rw [← hq_eq, (E4_eq_tateE4_and_tateShortA τ).2, hE4_re]
        have hlam4 : (2 * (Real.pi : ℂ) * I / (ω₁ : ℂ)) ^ 4 = (((r₀ ^ 4)⁻¹ : ℝ) : ℂ) := by
          rw [hlam_base, div_pow, Complex.I_pow_four]; push_cast; ring
        rw [hlam4]
        have hE4_ne0 : (E₄ τ).re ≠ 0 := fun h0 ↦ by simp [h0] at hE4A_pos
        have hA_calc : (r₀ ^ 4)⁻¹ * (-(E₄ τ).re / 48) = (A : ℝ) := by
          rw [hr₀_pow4]; field_simp [hA_r, hE4_ne0]
        have hc : (((r₀ ^ 4)⁻¹ : ℝ) : ℂ) * (-((E₄ τ).re : ℂ) / 48) =
            ((((r₀ ^ 4)⁻¹ : ℝ) * (-(E₄ τ).re / 48) : ℝ) : ℂ) := by push_cast; ring
        rw [hc, hA_calc]; norm_cast
      · rw [← hq_eq, (E6_eq_tateE6_and_tateShortB τ).2, hE6_0, hB]; simp
    · exact exists_real_tate_uniformization_params A B hΔ hA hB

/-! ## Section 3: Exact Evaluation `Ω_E = [E(ℝ) : E(ℝ)⁰] · ω₁` -/

theorem realCubic_shortWeierstrass (A B : ℤ) (x : ℝ) :
    realCubic (shortWeierstrassCurve (A : ℚ) (B : ℚ)) x =
      4 * x ^ 3 + 4 * (A : ℝ) * x + 4 * (B : ℝ) := by
  unfold realCubic
  simp only [shortWeierstrassCurve, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆]
  push_cast
  ring

private theorem XE_eq_implies_add_or_sub_mem_periodLattice
    {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    {z w : ℂ} (hz : z ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hw : w ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hEq : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z =
      XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) w) :
    z + w ∈ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)) ∨
      z - w ∈ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)) := by
  by_contra hnot
  push Not at hnot
  obtain ⟨hadd, hsub⟩ := hnot
  have hsig := sigmaE_add_mul_sub hω₁ τ hz hw hadd hsub
  dsimp only at hsig
  rw [hEq, sub_self, neg_zero, zero_mul, zero_mul] at hsig
  rcases mul_eq_zero.mp hsig with h0 | h0
  · exact hadd ((sigmaE_eq_zero_iff hω₁ τ (z + w)).mp h0)
  · exact hsub ((sigmaE_eq_zero_iff hω₁ τ (z - w)).mp h0)

private theorem cubic_factor_of_three_distinct_roots {K : Type*} [Field K]
    {A B a b c : K}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ^ 3 + A * a + B = 0)
    (hb : b ^ 3 + A * b + B = 0)
    (hc : c ^ 3 + A * c + B = 0) (x : K) :
    x ^ 3 + A * x + B = (x - a) * (x - b) * (x - c) := by
  have hab_diff : (a - b) * (a ^ 2 + a * b + b ^ 2 + A) = 0 := by
    linear_combination ha - hb
  have hA1 : a ^ 2 + a * b + b ^ 2 + A = 0 :=
    (mul_eq_zero.mp hab_diff).resolve_left (sub_ne_zero.mpr hab)
  have hac_diff : (a - c) * (a ^ 2 + a * c + c ^ 2 + A) = 0 := by
    linear_combination ha - hc
  have hA2 : a ^ 2 + a * c + c ^ 2 + A = 0 :=
    (mul_eq_zero.mp hac_diff).resolve_left (sub_ne_zero.mpr hac)
  have hbc_diff : (b - c) * (a + b + c) = 0 := by
    linear_combination hA1 - hA2
  have hsum0 : a + b + c = 0 :=
    (mul_eq_zero.mp hbc_diff).resolve_left (sub_ne_zero.mpr hbc)
  have hA_eq : A = a * b + a * c + b * c := by
    linear_combination hA1 - (a + b) * hsum0
  have hB_eq : B = -(a * b * c) := by
    rw [hA_eq] at ha
    linear_combination ha - a ^ 2 * hsum0
  rw [hA_eq, hB_eq]
  linear_combination (x ^ 2) * hsum0

private theorem realCubic_pos_set_of_disc_pos (A B : ℤ) {e₁ : ℝ}
    (hdisc : 0 < 4 * A ^ 3 + 27 * B ^ 2)
    (he₁ : e₁ ^ 3 + (A : ℝ) * e₁ + (B : ℝ) = 0) :
    {x : ℝ | 0 < realCubic (shortWeierstrassCurve (A : ℚ) (B : ℚ)) x} = Set.Ioi e₁ := by
  have hdisc_R : (0 : ℝ) < 4 * (A : ℝ) ^ 3 + 27 * (B : ℝ) ^ 2 := by exact_mod_cast hdisc
  have hB_eq : (B : ℝ) = -e₁ ^ 3 - (A : ℝ) * e₁ := by linarith
  have hid : (4 * (A : ℝ) + 3 * e₁ ^ 2) * ((A : ℝ) + 3 * e₁ ^ 2) ^ 2 =
      4 * (A : ℝ) ^ 3 + 27 * (B : ℝ) ^ 2 := by
    rw [hB_eq]; ring
  have h4A_3e1_pos : 0 < 4 * (A : ℝ) + 3 * e₁ ^ 2 := by
    have hsq_pos : 0 < ((A : ℝ) + 3 * e₁ ^ 2) ^ 2 := by
      rcases eq_or_ne ((A : ℝ) + 3 * e₁ ^ 2) 0 with h0 | hne
      · exfalso; rw [h0] at hid; linarith
      · exact sq_pos_of_ne_zero hne
    exact pos_of_mul_pos_left (by linarith) hsq_pos.le
  ext x
  change 0 < realCubic (shortWeierstrassCurve (A : ℚ) (B : ℚ)) x ↔ e₁ < x
  rw [realCubic_shortWeierstrass]
  have hfac : 4 * x ^ 3 + 4 * (A : ℝ) * x + 4 * (B : ℝ) =
      4 * (x - e₁) * ((x + e₁ / 2) ^ 2 + (4 * (A : ℝ) + 3 * e₁ ^ 2) / 4) := by
    rw [hB_eq]; ring
  rw [hfac]
  have hq_pos : 0 < (x + e₁ / 2) ^ 2 + (4 * (A : ℝ) + 3 * e₁ ^ 2) / 4 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (by linarith)
  constructor
  · intro hpos
    have h4x : 0 < 4 * (x - e₁) := pos_of_mul_pos_left hpos hq_pos.le
    linarith
  · intro hgt
    exact mul_pos (by linarith) hq_pos

private theorem realCubic_pos_set_of_three_roots (A B : ℤ) {e_lo e_hi e₁ : ℝ}
    (hlo_hi : e_lo < e_hi) (hhi_1 : e_hi < e₁)
    (hfac : ∀ x : ℝ, x ^ 3 + (A : ℝ) * x + (B : ℝ) = (x - e₁) * ((x - e_lo) * (x - e_hi))) :
    {x : ℝ | 0 < realCubic (shortWeierstrassCurve (A : ℚ) (B : ℚ)) x} =
      Set.Ioo e_lo e_hi ∪ Set.Ioi e₁ := by
  ext x
  change 0 < realCubic (shortWeierstrassCurve (A : ℚ) (B : ℚ)) x ↔
    x ∈ Set.Ioo e_lo e_hi ∪ Set.Ioi e₁
  rw [realCubic_shortWeierstrass, Set.mem_union, Set.mem_Ioo, Set.mem_Ioi]
  have h4 : 4 * x ^ 3 + 4 * (A : ℝ) * x + 4 * (B : ℝ) =
      4 * ((x - e₁) * ((x - e_lo) * (x - e_hi))) := by
    have hx := hfac x
    linear_combination 4 * hx
  rw [h4]
  constructor
  · intro hpos
    have hp : 0 < (x - e₁) * ((x - e_lo) * (x - e_hi)) := by linarith
    rcases lt_trichotomy x e₁ with hx1 | rfl | hx1
    · left
      have hneg1 : x - e₁ < 0 := by linarith
      have hprod_neg : (x - e_lo) * (x - e_hi) < 0 := by
        by_contra hge
        push Not at hge
        have hle0 : (x - e₁) * ((x - e_lo) * (x - e_hi)) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hneg1.le hge
        linarith
      rcases lt_or_ge x e_hi with hlt_hi | hge_hi
      · refine ⟨?_, hlt_hi⟩
        by_contra hle_lo
        push Not at hle_lo
        have hnn : 0 ≤ (x - e_lo) * (x - e_hi) :=
          mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
        linarith
      · exfalso
        have hnn : 0 ≤ (x - e_lo) * (x - e_hi) :=
          mul_nonneg (by linarith) (by linarith)
        linarith
    · simp at hp
    · exact Or.inr hx1
  · rintro (⟨hlo, hhi⟩ | h1)
    · have hneg1 : x - e₁ < 0 := by linarith
      have hneg2 : (x - e_lo) * (x - e_hi) < 0 :=
        mul_neg_of_pos_of_neg (by linarith) (by linarith)
      have hp : 0 < (x - e₁) * ((x - e_lo) * (x - e_hi)) :=
        mul_pos_of_neg_of_neg hneg1 hneg2
      linarith
    · have hpos1 : 0 < x - e₁ := by linarith
      have hpos2 : 0 < (x - e_lo) * (x - e_hi) :=
        mul_pos (by linarith) (by linarith)
      have hp : 0 < (x - e₁) * ((x - e_lo) * (x - e_hi)) := mul_pos hpos1 hpos2
      linarith

private theorem im_XE_and_YE_midline_of_pos_q
    {ω₁ q_r : ℝ} (hω₁ : 0 < ω₁) (hq_pos : 0 < q_r) (hq1 : |q_r| < 1)
    {τ : ℍ} (hq_eq : cexp (2 * Real.pi * I * (τ : ℂ)) = (q_r : ℂ)) (x : ℝ) :
    let z := (x : ℂ) + I * (ω₁ : ℂ) * (τ.im : ℂ) / 2
    (XE ω₁ (q_r : ℂ) z).im = 0 ∧
      (YE ω₁ (q_r : ℂ) z).im = 0 ∧
      ∃ k_re : ℤ, (τ : ℂ).re = (k_re : ℝ) := by
  intro z
  have hqC1 : ‖(q_r : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hq1
  have hqC0 : (q_r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq_pos.ne'
  -- From `cexp (2 π i τ) = q_r > 0`, deduce `exp (-2 π τ.im) = q_r` and `∃ k : ℤ, τ.re = k`.
  have hexp_re_im :
      2 * (Real.pi : ℂ) * I * (τ : ℂ) =
        ((-2 * Real.pi * (τ : ℂ).im : ℝ) : ℂ) +
          ((2 * Real.pi * (τ : ℂ).re : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp
  have hnorm_q : Real.exp (-2 * Real.pi * (τ : ℂ).im) = q_r := by
    have hn := congrArg norm hq_eq
    rw [hexp_re_im, Complex.norm_exp, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq_pos] at hn
    exact hn
  have hexp_phase : cexp (((2 * Real.pi * (τ : ℂ).re : ℝ) : ℂ) * I) = 1 := by
    have hmul : cexp (((-2 * Real.pi * (τ : ℂ).im : ℝ) : ℂ)) *
        cexp (((2 * Real.pi * (τ : ℂ).re : ℝ) : ℂ) * I) = (q_r : ℂ) := by
      rw [← Complex.exp_add, ← hexp_re_im, hq_eq]
    rw [← Complex.ofReal_exp, hnorm_q] at hmul
    exact mul_left_cancel₀ hqC0 (hmul.trans (mul_one _).symm)
  obtain ⟨k_re, hk_re_raw⟩ := Complex.exp_eq_one_iff.mp hexp_phase
  have hk_re : (τ : ℂ).re = (k_re : ℝ) := by
    have h2pi_ne : (2 : ℂ) * (Real.pi : ℂ) * I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hc : ((τ : ℂ).re : ℂ) * (2 * (Real.pi : ℂ) * I) =
        (k_re : ℂ) * (2 * (Real.pi : ℂ) * I) := by
      push_cast at hk_re_raw ⊢
      linear_combination hk_re_raw
    exact_mod_cast mul_right_cancel₀ h2pi_ne hc
  set u := uParam ω₁ z
  have hω₁_ne : (ω₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω₁.ne'
  have hconj_u : starRingEnd ℂ u = (q_r : ℂ) * u⁻¹ := by
    have hprod : starRingEnd ℂ u * u = (q_r : ℂ) := by
      dsimp only [u, uParam]
      rw [← Complex.exp_conj, ← Complex.exp_add, ← hnorm_q, Complex.ofReal_exp]
      congr 1
      dsimp only [z]
      apply Complex.ext
      · simp [div_eq_mul_inv]; field_simp [hω₁.ne']; norm_num
      · simp [div_eq_mul_inv]
    calc starRingEnd ℂ u
        = (starRingEnd ℂ u * u) * u⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ (uParam_ne_zero ω₁ z), mul_one]
      _ = (q_r : ℂ) * u⁻¹ := by rw [hprod]
  have hconj_q : starRingEnd ℂ (q_r : ℂ) = (q_r : ℂ) := Complex.conj_ofReal q_r
  have hconj_XK : ∀ v : ℂ, starRingEnd ℂ (tateXKernel v) = tateXKernel (starRingEnd ℂ v) := by
    intro v; unfold tateXKernel; simp
  have hconj_YK : ∀ v : ℂ, starRingEnd ℂ (tateYKernel v) = tateYKernel (starRingEnd ℂ v) := by
    intro v; unfold tateYKernel; simp
  have hconj_s1 : starRingEnd ℂ (tateS 1 (q_r : ℂ)) = tateS 1 (q_r : ℂ) :=
    Complex.conj_eq_iff_im.mpr (im_tateS_ofReal hq1 1)
  have hconj_x : starRingEnd ℂ (tateShortX u (q_r : ℂ)) = tateShortX u (q_r : ℂ) := by
    have h1 : starRingEnd ℂ (tateShortX u (q_r : ℂ)) = tateShortX (starRingEnd ℂ u) (q_r : ℂ) := by
      unfold tateShortX
      rw [tateX_eq_series u (q_r : ℂ), tateX_eq_series (starRingEnd ℂ u) (q_r : ℂ)]
      simp only [map_add, map_sub, map_mul, map_div₀, map_ofNat, map_one, map_pow, map_inv₀,
        hconj_s1, hconj_XK, hconj_q, Complex.conj_tsum]
    rw [h1, hconj_u]
    have hshift := complex_tateShortX_zpow_mul (u := u⁻¹) hqC0 hqC1 1
    rw [zpow_one] at hshift
    rw [hshift, tateShortX_inv]
  have hconj_y : starRingEnd ℂ (tateShortY u (q_r : ℂ)) = -tateShortY u (q_r : ℂ) := by
    have h1 : starRingEnd ℂ (tateShortY u (q_r : ℂ)) = tateShortY (starRingEnd ℂ u) (q_r : ℂ) := by
      unfold tateShortY tateY tateX bilateralTateSum
      simp only [map_add, map_sub, map_mul, map_div₀, map_ofNat, map_pow, map_inv₀,
        hconj_s1, hconj_YK, hconj_XK, hconj_q, Complex.conj_tsum]
    rw [h1, hconj_u]
    have hshift := complex_tateShortY_zpow_mul (u := u⁻¹) hqC0 hqC1 1
    rw [zpow_one] at hshift
    rw [hshift, complex_tateShortY_inv hqC1]
  have hconj_lam : starRingEnd ℂ (scaleLam ω₁) = -scaleLam ω₁ := by
    unfold scaleLam; simp [map_div₀, map_ofNat]; ring
  refine ⟨?_, ?_, k_re, hk_re⟩
  · apply Complex.conj_eq_iff_im.mp
    unfold XE; rw [map_mul, map_pow, hconj_lam, hconj_x]; ring
  · apply Complex.conj_eq_iff_im.mp
    unfold YE; rw [map_mul, map_pow, hconj_lam, hconj_y]; ring

/-- **Exact Identity Between `realPeriod` and the Real-`q` Tate Fundamental Period `ω₁`**:
On any integral short Weierstrass elliptic curve `E = shortWeierstrassCurve (A : ℚ) (B : ℚ)`
(`4 A³ + 27 B² ≠ 0`) with real-`q` Tate parameters `(τ, q_r, ω₁)`, the Lebesgue Néron real period
`realPeriod E` equals `(if 4 * A ^ 3 + 27 * B ^ 2 < 0 then 2 else 1) * ω₁` (two real connected
components when `Δ_E = -16(4A³ + 27B²) > 0`, i.e. `q_r > 0`, and one real connected component
when `Δ_E < 0`, i.e. `q_r < 0`). -/
theorem realPeriod_shortIntegral_eq_mul_omega1 (A B : ℤ)
    [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    {τ : ℍ} {q_r ω₁ : ℝ}
    (hq0 : 0 < |q_r|) (hq1 : |q_r| < 1) (hω₁ : 0 < ω₁)
    (hq_eq : cexp (2 * Real.pi * I * (τ : ℂ)) = (q_r : ℂ))
    (hA : ((2 * Real.pi * I / (ω₁ : ℂ)) ^ 4) * tateShortA (q_r : ℂ) = (A : ℂ))
    (hB : ((2 * Real.pi * I / (ω₁ : ℂ)) ^ 6) * tateShortB (q_r : ℂ) = (B : ℂ)) :
    realPeriod (shortWeierstrassCurve (A : ℚ) (B : ℚ)) =
      (if 4 * A ^ 3 + 27 * B ^ 2 < 0 then (2 : ℝ) else 1) * ω₁ := by
  let E := shortWeierstrassCurve (A : ℚ) (B : ℚ)
  set q := cexp (2 * Real.pi * I * (τ : ℂ))
  set Λ := periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))
  have hq_ne0 : q_r ≠ 0 := abs_pos.mp hq0
  have hqC1 : ‖(q_r : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hq1
  have hA_τ : scaleLam ω₁ ^ 4 * tateShortA q = (A : ℂ) := by
    unfold scaleLam; rw [hq_eq]; exact hA
  have hB_τ : scaleLam ω₁ ^ 6 * tateShortB q = (B : ℂ) := by
    unfold scaleLam; rw [hq_eq]; exact hB
  -- Relate `4 * A ^ 3 + 27 * B ^ 2` to `(ModularForm.discriminant τ).re`:
  obtain ⟨hE4_c, hE6_c, _, hΔ_mod_eq, hΔ_pos_of_q, hΔ_neg_of_q⟩ :=
    real_E4_E6_discriminant_of_real_q τ hq_eq hq1 hq_ne0
  set e4r : ℝ := (E₄ τ).re
  set e6r : ℝ := (E₆ τ).re
  set dmr : ℝ := (ModularForm.discriminant τ).re
  set r_lam : ℝ := 2 * Real.pi / ω₁
  have hr_lam_pos : 0 < r_lam := div_pos (mul_pos two_pos Real.pi_pos) hω₁
  have hlam_pow4 : ((2 * (Real.pi : ℂ) * I / (ω₁ : ℂ)) ^ 4) = ((r_lam ^ 4 : ℝ) : ℂ) := by
    have h1 : 2 * (Real.pi : ℂ) * I / (ω₁ : ℂ) = (r_lam : ℂ) * I := by
      dsimp [r_lam]; push_cast; ring
    rw [h1, mul_pow, Complex.I_pow_four, mul_one]; push_cast; rfl
  have hlam_pow6 : ((2 * (Real.pi : ℂ) * I / (ω₁ : ℂ)) ^ 6) = -((r_lam ^ 6 : ℝ) : ℂ) := by
    have h1 : 2 * (Real.pi : ℂ) * I / (ω₁ : ℂ) = (r_lam : ℂ) * I := by
      dsimp [r_lam]; push_cast; ring
    have hI6 : (I : ℂ) ^ 6 = -1 := by
      calc (I : ℂ) ^ 6 = ((I : ℂ) ^ 2) ^ 3 := by ring
        _ = (-1) ^ 3 := by rw [Complex.I_sq]
        _ = -1 := by norm_num
    rw [h1, mul_pow, hI6]; push_cast; ring
  have hA_real : (A : ℝ) = -(r_lam ^ 4) * e4r / 48 := by
    have hc : ((A : ℝ) : ℂ) = (((-(r_lam ^ 4) * e4r / 48 : ℝ)) : ℂ) := by
      calc ((A : ℝ) : ℂ) = (A : ℂ) := by norm_cast
        _ = ((2 * (Real.pi : ℂ) * I / (ω₁ : ℂ)) ^ 4) * tateShortA q := by
          rw [← hA, hq_eq]
        _ = (((-(r_lam ^ 4) * e4r / 48 : ℝ)) : ℂ) := by
          rw [(E4_eq_tateE4_and_tateShortA τ).2, hlam_pow4, hE4_c]
          push_cast; ring
    exact Complex.ofReal_inj.mp hc
  have hB_real : (B : ℝ) = -(r_lam ^ 6) * e6r / 864 := by
    have hc : ((B : ℝ) : ℂ) = (((-(r_lam ^ 6) * e6r / 864 : ℝ)) : ℂ) := by
      calc ((B : ℝ) : ℂ) = (B : ℂ) := by norm_cast
        _ = ((2 * (Real.pi : ℂ) * I / (ω₁ : ℂ)) ^ 6) * tateShortB q := by
          rw [← hB, hq_eq]
        _ = (((-(r_lam ^ 6) * e6r / 864 : ℝ)) : ℂ) := by
          rw [(E6_eq_tateE6_and_tateShortB τ).2, hlam_pow6, hE6_c]
          push_cast; ring
    exact Complex.ofReal_inj.mp hc
  have h4A3_27B2 :
      ((4 * A ^ 3 + 27 * B ^ 2 : ℤ) : ℝ) =
        -(r_lam ^ 12 / 16) * dmr := by
    have hd : dmr = (e4r ^ 3 - e6r ^ 2) / 1728 := hΔ_mod_eq
    push_cast
    rw [hA_real, hB_real, hd]
    ring
  -- Lattice membership helper via coordinates `(ω₁, ω₁ * τ)`:
  have hmem_Λ_coords : ∀ {z : ℂ}, z ∈ Λ →
      ∃ m₁ m₂ : ℤ, z.re = (m₁ : ℝ) * ω₁ + (m₂ : ℝ) * ω₁ * (τ : ℂ).re ∧
        z.im = (m₂ : ℝ) * ω₁ * (τ : ℂ).im := by
    rintro z ⟨m₁, m₂, hm⟩
    refine ⟨m₁, m₂, ?_, ?_⟩
    · have hre := congrArg Complex.re hm
      simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
        Complex.ofReal_re, Complex.ofReal_im] at hre
      linarith
    · have him := congrArg Complex.im hm
      simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
        Complex.ofReal_re, Complex.ofReal_im] at him
      linarith
  have hω₁_im_pos : 0 < ω₁ * (τ : ℂ).im := mul_pos hω₁ τ.im_pos
  have hreal_not_Λ : ∀ {t : ℝ}, 0 < t → t < ω₁ → (t : ℂ) ∉ Λ := by
    intro t ht0 ht1 hmem
    obtain ⟨m₁, m₂, hre, him⟩ := hmem_Λ_coords hmem
    rw [Complex.ofReal_im] at him
    have hm₂0 : (m₂ : ℝ) = 0 := by
      have h : (m₂ : ℝ) * (ω₁ * (τ : ℂ).im) = 0 := by linarith
      exact (mul_eq_zero.mp h).resolve_right hω₁_im_pos.ne'
    have hm₂_z : m₂ = 0 := Int.cast_eq_zero.mp hm₂0
    subst hm₂_z
    rw [Complex.ofReal_re, Int.cast_zero, zero_mul, zero_mul, add_zero] at hre
    have hgt : (0 : ℝ) < (m₁ : ℝ) := by nlinarith
    have hlt : (m₁ : ℝ) < 1 := by nlinarith
    have h1 : (0 : ℤ) < m₁ := by exact_mod_cast hgt
    have h2 : m₁ < 1 := by exact_mod_cast hlt
    omega
  -- Three half-periods `z₁ = ω₁/2`, `z₂ = ω₁*τ/2`, `z₃ = (ω₁ + ω₁*τ)/2`:
  let z₁ : ℂ := (ω₁ : ℂ) / 2
  let z₂ : ℂ := ((ω₁ : ℂ) * (τ : ℂ)) / 2
  let z₃ : ℂ := ((ω₁ : ℂ) + (ω₁ : ℂ) * (τ : ℂ)) / 2
  have hz₁_not_Λ : z₁ ∉ Λ := by
    have heq : z₁ = ((ω₁ / 2 : ℝ) : ℂ) := by dsimp [z₁]; push_cast; rfl
    rw [heq]; exact hreal_not_Λ (by linarith) (by linarith)
  have him_half_not_int : ∀ {w : ℂ}, w.im = ω₁ * (τ : ℂ).im / 2 → w ∉ Λ := by
    intro w hw hmem
    obtain ⟨_, m₂, _, him⟩ := hmem_Λ_coords hmem
    rw [hw] at him
    have h2m : ((2 * m₂ : ℤ) : ℝ) = 1 := by
      push_cast
      apply mul_right_cancel₀ hω₁_im_pos.ne'
      linarith
    have hZ : 2 * m₂ = 1 := by exact_mod_cast h2m
    omega
  have hz₂_not_Λ : z₂ ∉ Λ := by
    refine him_half_not_int ?_
    dsimp [z₂]
    simp [Complex.div_ofNat_im, Complex.mul_im]
  have hz₃_not_Λ : z₃ ∉ Λ := by
    refine him_half_not_int ?_
    dsimp [z₃]
    simp [Complex.div_ofNat_im, Complex.add_im, Complex.mul_im]
  have h2z₁_Λ : 2 * z₁ ∈ Λ := ⟨1, 0, by dsimp [z₁]; simp; ring⟩
  have h2z₂_Λ : 2 * z₂ ∈ Λ := ⟨0, 1, by dsimp [z₂]; simp; ring⟩
  have h2z₃_Λ : 2 * z₃ ∈ Λ := ⟨1, 1, by dsimp [z₃]; simp; ring⟩
  let e₁_C := XE ω₁ q z₁
  let e₂_C := XE ω₁ q z₂
  let e₃_C := XE ω₁ q z₃
  have hroot_of_half : ∀ {w : ℂ}, w ∉ Λ → 2 * w ∈ Λ →
      (XE ω₁ q w) ^ 3 + (A : ℂ) * (XE ω₁ q w) + (B : ℂ) = 0 := by
    intro w hw h2w
    have hc := YE_sq_eq_cubic hω₁ τ hA_τ hB_τ hw
    rw [YE_eq_zero_of_two_mul_mem_periodLattice hω₁ τ h2w, zero_pow (by norm_num)] at hc
    exact hc.symm
  have he₁_C_root := hroot_of_half hz₁_not_Λ h2z₁_Λ
  have he₂_C_root := hroot_of_half hz₂_not_Λ h2z₂_Λ
  have he₃_C_root := hroot_of_half hz₃_not_Λ h2z₃_Λ
  have he₁_ne_e₂ : e₁_C ≠ e₂_C := by
    intro heq
    rcases XE_eq_implies_add_or_sub_mem_periodLattice hω₁ τ hz₁_not_Λ hz₂_not_Λ heq with h | h
    · exact him_half_not_int (by dsimp [z₁, z₂]; simp [Complex.div_ofNat_im, Complex.mul_im]) h
    · exact him_half_not_int (by
        have him : (-(z₁ - z₂)).im = ω₁ * (τ : ℂ).im / 2 := by
          dsimp [z₁, z₂]; simp [Complex.div_ofNat_im, Complex.mul_im]
        exact him) (neg_mem_periodLattice h)
  have he₁_ne_e₃ : e₁_C ≠ e₃_C := by
    intro heq
    rcases XE_eq_implies_add_or_sub_mem_periodLattice hω₁ τ hz₁_not_Λ hz₃_not_Λ heq with h | h
    · exact him_half_not_int
        (by dsimp [z₁, z₃]; simp [Complex.div_ofNat_im, Complex.add_im, Complex.mul_im]) h
    · exact him_half_not_int (by
        dsimp [z₁, z₃]; simp [Complex.div_ofNat_im, Complex.add_im, Complex.mul_im])
        (neg_mem_periodLattice h)
  have he₂_ne_e₃ : e₂_C ≠ e₃_C := by
    intro heq
    rcases XE_eq_implies_add_or_sub_mem_periodLattice hω₁ τ hz₂_not_Λ hz₃_not_Λ heq with h | h
    · have hsub : (z₂ + z₃) - (ω₁ : ℂ) * (τ : ℂ) ∈ Λ :=
        sub_mem_periodLattice h ⟨0, 1, by simp⟩
      have heq_z : (z₂ + z₃) - (ω₁ : ℂ) * (τ : ℂ) = z₁ := by dsimp [z₁, z₂, z₃]; ring
      rw [heq_z] at hsub
      exact hz₁_not_Λ hsub
    · have hneg : z₃ - z₂ ∈ Λ := by simpa using neg_mem_periodLattice h
      have heq_z : z₃ - z₂ = z₁ := by dsimp [z₁, z₂, z₃]; ring
      rw [heq_z] at hneg
      exact hz₁_not_Λ hneg
  have hcubic_factor_C : ∀ X : ℂ,
      X ^ 3 + (A : ℂ) * X + (B : ℂ) = (X - e₁_C) * (X - e₂_C) * (X - e₃_C) :=
    cubic_factor_of_three_distinct_roots he₁_ne_e₂ he₁_ne_e₃ he₂_ne_e₃
      he₁_C_root he₂_C_root he₃_C_root
  -- Hence `YE ω₁ q w = 0` (`w ∉ Λ`) implies `2 * w ∈ Λ`:
  have hYE_ne0_of_two_not_Λ : ∀ {w : ℂ}, w ∉ Λ → 2 * w ∉ Λ → YE ω₁ q w ≠ 0 := by
    intro w hw h2w hY0
    have hc := (YE_sq_eq_cubic hω₁ τ hA_τ hB_τ hw).symm
    rw [hY0, zero_pow (by norm_num), hcubic_factor_C (XE ω₁ q w)] at hc
    have hmem_2 : ∀ {u : ℂ}, u ∉ Λ → 2 * u ∈ Λ → XE ω₁ q w = XE ω₁ q u → False := by
      intro u hu h2u hXeq
      rcases XE_eq_implies_add_or_sub_mem_periodLattice hω₁ τ hw hu hXeq with h | h
      · have h1 := sub_mem_periodLattice (add_mem_periodLattice h h) h2u
        have hid : (w + u) + (w + u) - 2 * u = 2 * w := by ring
        rw [hid] at h1; exact h2w h1
      · have h1 := add_mem_periodLattice (add_mem_periodLattice h h) h2u
        have hid : (w - u) + (w - u) + 2 * u = 2 * w := by ring
        rw [hid] at h1; exact h2w h1
    rcases mul_eq_zero.mp hc with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact hmem_2 hz₁_not_Λ h2z₁_Λ (sub_eq_zero.mp h1)
      · exact hmem_2 hz₂_not_Λ h2z₂_Λ (sub_eq_zero.mp h2)
    · exact hmem_2 hz₃_not_Λ h2z₃_Λ (sub_eq_zero.mp h3)
  -- Real root `e₁ = (XE ω₁ q_r (ω₁ / 2)).re`:
  set e₁ : ℝ := (XE ω₁ (q_r : ℂ) ((ω₁ / 2 : ℝ) : ℂ)).re
  have hz₁_cast : z₁ = ((ω₁ / 2 : ℝ) : ℂ) := by dsimp [z₁]; push_cast; rfl
  have he₁_C_eq : e₁_C = (e₁ : ℂ) := by
    dsimp [e₁_C]
    rw [hq_eq, hz₁_cast]
    exact Complex.ext rfl (by simpa using (im_XE_and_YE_ofReal hω₁ hq1 (ω₁ / 2)).1)
  have he₁_root : e₁ ^ 3 + (A : ℝ) * e₁ + (B : ℝ) = 0 := by
    have hc : (((e₁ ^ 3 + (A : ℝ) * e₁ + (B : ℝ) : ℝ)) : ℂ) = 0 := by
      push_cast; rw [← he₁_C_eq]; exact he₁_C_root
    exact Complex.ofReal_eq_zero.mp hc
  -- Common integrand and interval `s₁ = Ioo 0 (ω₁ / 2)`:
  let s₁ : Set ℝ := Set.Ioo (0 : ℝ) (ω₁ / 2)
  have hs₁_meas : MeasurableSet s₁ := measurableSet_Ioo
  let g_int : ℝ → ℝ := fun x ↦ 2 / Real.sqrt (realCubic E x)
  have hint_const_s₁ : ∫ _t in s₁, (2 : ℝ) = ω₁ := by
    rw [MeasureTheory.setIntegral_const, Real.volume_real_Ioo,
      max_eq_left (by linarith : (0 : ℝ) ≤ ω₁ / 2 - 0)]
    dsimp [smul_eq_mul]; ring
  -- Branch 1 parametrization `f₁ : t ↦ (XE ω₁ q_r t).re` on `s₁`:
  let f₁ : ℝ → ℝ := fun t ↦ (XE ω₁ (q_r : ℂ) (t : ℂ)).re
  let f₁' : ℝ → ℝ := fun t ↦ 2 * (YE ω₁ (q_r : ℂ) (t : ℂ)).re
  have hf₁_not_Λ : ∀ {t : ℝ}, t ∈ Set.Ioc (0 : ℝ) (ω₁ / 2) → (t : ℂ) ∉ Λ :=
    fun ht ↦ hreal_not_Λ ht.1 (lt_of_le_of_lt ht.2 (by linarith))
  have hf₁_2not_Λ : ∀ {t : ℝ}, t ∈ s₁ → 2 * (t : ℂ) ∉ Λ := by
    intro t ht
    have hcast : 2 * (t : ℂ) = ((2 * t : ℝ) : ℂ) := by push_cast; ring
    rw [hcast]
    exact hreal_not_Λ (by linarith [ht.1]) (by linarith [ht.2])
  have hf₁_deriv : ∀ t ∈ s₁, HasDerivWithinAt f₁ (f₁' t) s₁ t := by
    intro t ht
    have hdC : HasDerivAt (XE ω₁ (q_r : ℂ)) (2 * YE ω₁ (q_r : ℂ) (t : ℂ)) (t : ℂ) := by
      rw [← hq_eq]
      exact (hasDerivAt_ZE_and_XE hω₁ τ (hf₁_not_Λ ⟨ht.1, ht.2.le⟩)).2
    have hd_re :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
        (hdC.scomp t (Complex.ofRealCLM.hasDerivAt (x := t)))
    have hval : Complex.reCLM (Complex.ofRealCLM 1 • (2 * YE ω₁ (q_r : ℂ) (t : ℂ))) = f₁' t := by
      simp [f₁']
    rw [hval] at hd_re
    exact hd_re.hasDerivWithinAt
  have hf₁_inj : Set.InjOn f₁ (Set.Ioc (0 : ℝ) (ω₁ / 2)) := by
    intro t₁ ht₁ t₂ ht₂ heq
    by_contra hne
    have heqC : XE ω₁ q (t₁ : ℂ) = XE ω₁ q (t₂ : ℂ) := by
      rw [hq_eq]
      exact Complex.ext heq
        (by rw [(im_XE_and_YE_ofReal hω₁ hq1 t₁).1, (im_XE_and_YE_ofReal hω₁ hq1 t₂).1])
    rcases XE_eq_implies_add_or_sub_mem_periodLattice hω₁ τ
      (hf₁_not_Λ ht₁) (hf₁_not_Λ ht₂) heqC with hadd | hsub
    · have hc : (t₁ : ℂ) + (t₂ : ℂ) = ((t₁ + t₂ : ℝ) : ℂ) := by push_cast; rfl
      rw [hc] at hadd
      exact hreal_not_Λ (add_pos ht₁.1 ht₂.1) (by
        rcases lt_or_gt_of_ne hne with hlt | hgt <;> linarith [ht₁.2, ht₂.2]) hadd
    · rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hneg := neg_mem_periodLattice hsub
        have hc : -((t₁ : ℂ) - (t₂ : ℂ)) = ((t₂ - t₁ : ℝ) : ℂ) := by push_cast; ring
        rw [hc] at hneg
        exact hreal_not_Λ (by linarith) (by linarith [ht₁.1, ht₂.2]) hneg
      · have hc : (t₁ : ℂ) - (t₂ : ℂ) = ((t₁ - t₂ : ℝ) : ℂ) := by push_cast; rfl
        rw [hc] at hsub
        exact hreal_not_Λ (by linarith) (by linarith [ht₂.1, ht₁.2]) hsub
  have hf₁_cont : ContinuousOn f₁ (Set.Ioc (0 : ℝ) (ω₁ / 2)) := by
    have hdiff_on : DifferentiableOn ℂ (XE ω₁ q) Λᶜ := differentiableOn_XE hω₁ τ
    rw [hq_eq] at hdiff_on
    refine Complex.continuous_re.comp_continuousOn
      (hdiff_on.continuousOn.comp Complex.continuous_ofReal.continuousOn fun t ht ↦ ?_)
    exact hf₁_not_Λ ht
  -- Pole limit `t² * f₁ t → 1` as `t → 0⁺`, so `f₁` reaches arbitrarily large positive values:
  have hf₁_large : ∀ M : ℝ, ∃ t₁ ∈ s₁, M < f₁ t₁ := by
    intro M
    have hz2 := tendsto_sq_mul_XE_zero hω₁ hqC1
    have hmap : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · exact (Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      · rw [eventually_nhdsWithin_iff]
        exact Filter.Eventually.of_forall fun x hx ↦
          Complex.ofReal_ne_zero.mpr (Set.mem_Ioi.mp hx).ne'
    have hc := (Complex.continuous_re.tendsto 1).comp (hz2.comp hmap)
    have hre_lim : Tendsto (fun x : ℝ ↦ x ^ 2 * f₁ x) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      refine hc.congr fun x ↦ ?_
      dsimp only [Function.comp_def, f₁]
      have hcast : ((x : ℂ) ^ 2) = ((x ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.re_ofReal_mul]
    let M_hi : ℝ := max (M + 1) 1
    have hM_hi_pos : 0 < M_hi := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    let δ_x : ℝ := min (ω₁ / 4) (1 / (2 * Real.sqrt M_hi))
    have hδ_x_pos : 0 < δ_x := by dsimp [δ_x]; positivity
    have hev : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), (1 / 2 : ℝ) < x ^ 2 * f₁ x :=
      hre_lim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨r₀, hr₀_pos, hr₀⟩ := hev
    set x₁ : ℝ := min δ_x (r₀ / 2)
    have hx₁_pos : 0 < x₁ := lt_min hδ_x_pos (half_pos hr₀_pos)
    have hx₁_lt : x₁ < ω₁ / 2 :=
      calc x₁ ≤ δ_x := min_le_left _ _
        _ ≤ ω₁ / 4 := min_le_left _ _
        _ < ω₁ / 2 := by linarith
    have hdist : dist x₁ 0 < r₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hx₁_pos]
      exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr₀_pos)
    have h12 : (1 / 2 : ℝ) < x₁ ^ 2 * f₁ x₁ := hr₀ hdist hx₁_pos
    have hx₁_sq : x₁ ^ 2 ≤ 1 / (4 * M_hi) := by
      have hle : x₁ ≤ 1 / (2 * Real.sqrt M_hi) :=
        (min_le_left _ _).trans (min_le_right _ _)
      calc x₁ ^ 2 ≤ (1 / (2 * Real.sqrt M_hi)) ^ 2 := pow_le_pow_left₀ hx₁_pos.le hle 2
        _ = 1 / (4 * (Real.sqrt M_hi ^ 2)) := by ring
        _ = 1 / (4 * M_hi) := by rw [Real.sq_sqrt hM_hi_pos.le]
    have hf₁_pos : 0 < f₁ x₁ := by nlinarith [sq_pos_of_pos hx₁_pos]
    have hmul : (1 / 2 : ℝ) < (1 / (4 * M_hi)) * f₁ x₁ :=
      lt_of_lt_of_le h12 (mul_le_mul_of_nonneg_right hx₁_sq hf₁_pos.le)
    have h4M : 0 < 4 * M_hi := by positivity
    have hclear : 2 * M_hi < f₁ x₁ := by
      rw [one_div_mul_eq_div, lt_div_iff₀ h4M] at hmul; linarith
    exact ⟨x₁, ⟨hx₁_pos, hx₁_lt⟩,
      lt_of_le_of_lt ((le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _))
        (by linarith)⟩
  have hf₁_half : f₁ (ω₁ / 2) = e₁ := rfl
  have hf₁_image : f₁ '' s₁ = Set.Ioi e₁ := by
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      change e₁ < f₁ t
      by_contra hle
      push Not at hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · have h_eq_half : t = ω₁ / 2 :=
          hf₁_inj ⟨ht.1, ht.2.le⟩ ⟨by linarith, le_rfl⟩ (heq.trans hf₁_half.symm)
        linarith [ht.2]
      · obtain ⟨t₁, ht₁, ht₁_gt⟩ := hf₁_large e₁
        rcases le_or_gt t₁ t with h_le | h_gt
        · obtain ⟨t₀, ht₀, ht₀_eq⟩ := intermediate_value_Icc' h_le
            (hf₁_cont.mono (fun u hu ↦ ⟨lt_of_lt_of_le ht₁.1 hu.1,
              le_trans hu.2 ht.2.le⟩))
            ⟨hlt.le, ht₁_gt.le⟩
          have h_eq_half : t₀ = ω₁ / 2 :=
            hf₁_inj ⟨lt_of_lt_of_le ht₁.1 ht₀.1, le_trans ht₀.2 ht.2.le⟩
              ⟨by linarith, le_rfl⟩ (ht₀_eq.trans hf₁_half.symm)
          linarith [ht₀.2, ht.2]
        · obtain ⟨t₀, ht₀, ht₀_eq⟩ := intermediate_value_Icc h_gt.le
            (hf₁_cont.mono (fun u hu ↦ ⟨lt_of_lt_of_le ht.1 hu.1,
              le_trans hu.2 ht₁.2.le⟩))
            ⟨hlt.le, ht₁_gt.le⟩
          have h_eq_half : t₀ = ω₁ / 2 :=
            hf₁_inj ⟨lt_of_lt_of_le ht.1 ht₀.1, le_trans ht₀.2 ht₁.2.le⟩
              ⟨by linarith, le_rfl⟩ (ht₀_eq.trans hf₁_half.symm)
          linarith [ht₀.2, ht₁.2]
    · intro hy
      change e₁ < y at hy
      obtain ⟨t₁, ht₁, ht₁_gt⟩ := hf₁_large y
      obtain ⟨t₀, ht₀, ht₀_eq⟩ := intermediate_value_Icc' ht₁.2.le
        (hf₁_cont.mono (fun u hu ↦ ⟨lt_of_lt_of_le ht₁.1 hu.1, hu.2⟩))
        ⟨by rw [hf₁_half]; exact hy.le, ht₁_gt.le⟩
      have ht₀_ne : t₀ ≠ ω₁ / 2 := by
        intro heq; subst heq; rw [hf₁_half] at ht₀_eq; exact hy.ne ht₀_eq
      exact ⟨t₀, ⟨lt_of_lt_of_le ht₁.1 ht₀.1, lt_of_le_of_ne ht₀.2 ht₀_ne⟩, ht₀_eq⟩
  have hf₁_integrand : ∀ t ∈ s₁, |f₁' t| • g_int (f₁ t) = 2 := by
    intro t ht
    set y := (YE ω₁ (q_r : ℂ) (t : ℂ)).re
    have hX_c : XE ω₁ q (t : ℂ) = (f₁ t : ℂ) := by
      rw [hq_eq]; exact Complex.ext rfl (by simpa using (im_XE_and_YE_ofReal hω₁ hq1 t).1)
    have hY_c : YE ω₁ q (t : ℂ) = (y : ℂ) := by
      rw [hq_eq]; exact Complex.ext rfl (by simpa using (im_XE_and_YE_ofReal hω₁ hq1 t).2)
    have hy_ne0 : y ≠ 0 := by
      intro h0
      apply hYE_ne0_of_two_not_Λ (hf₁_not_Λ ⟨ht.1, ht.2.le⟩) (hf₁_2not_Λ ht)
      rw [hY_c, h0, Complex.ofReal_zero]
    have hy_sq : y ^ 2 = (f₁ t) ^ 3 + (A : ℝ) * (f₁ t) + (B : ℝ) := by
      have hc := YE_sq_eq_cubic hω₁ τ hA_τ hB_τ (hf₁_not_Λ ⟨ht.1, ht.2.le⟩)
      rw [hX_c, hY_c] at hc
      exact_mod_cast hc
    have hcub_eq : realCubic E (f₁ t) = (2 * |y|) ^ 2 := by
      dsimp [E]; rw [realCubic_shortWeierstrass]
      have hsq_abs : |y| ^ 2 = y ^ 2 := sq_abs y
      linarith
    have h2abs_pos : 0 < 2 * |y| := mul_pos two_pos (abs_pos.mpr hy_ne0)
    have hsqrt : Real.sqrt (realCubic E (f₁ t)) = 2 * |y| := by
      rw [hcub_eq, Real.sqrt_sq h2abs_pos.le]
    have habs_f1' : |f₁' t| = 2 * |y| := by
      dsimp [f₁', y]; rw [abs_mul, abs_of_pos two_pos]
    simp only [g_int, smul_eq_mul, hsqrt, habs_f1']
    field_simp [h2abs_pos.ne']
  have hint_Ioi : ∫ x in Set.Ioi e₁, g_int x = ω₁ := by
    rw [← hf₁_image, MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      hs₁_meas hf₁_deriv (hf₁_inj.mono Set.Ioo_subset_Ioc_self) g_int]
    calc ∫ t in s₁, |f₁' t| • g_int (f₁ t)
        = ∫ _t in s₁, (2 : ℝ) :=
          MeasureTheory.setIntegral_congr_fun hs₁_meas hf₁_integrand
      _ = ω₁ := hint_const_s₁
  have hs₁_fin : MeasureTheory.volume s₁ ≠ ⊤ := by
    dsimp [s₁]; rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne
  have hintble_Ioi : IntegrableOn g_int (Set.Ioi e₁) := by
    rw [← hf₁_image, MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
      hs₁_meas hf₁_deriv (hf₁_inj.mono Set.Ioo_subset_Ioc_self) g_int]
    exact (integrableOn_const (hs := hs₁_fin)).congr_fun
      (fun t ht ↦ (hf₁_integrand t ht).symm) hs₁_meas
  -- Now split into `q_r < 0` (`4 A³ + 27 B² > 0`) vs `0 < q_r` (`4 A³ + 27 B² < 0`):
  rcases lt_or_gt_of_ne hq_ne0 with hq_neg | hq_pos
  · -- Single real component (`q_r < 0`):
    have hΔ_neg : dmr < 0 := hΔ_neg_of_q hq_neg
    have hdisc_pos_R : (0 : ℝ) < ((4 * A ^ 3 + 27 * B ^ 2 : ℤ) : ℝ) := by
      rw [h4A3_27B2]
      exact mul_pos_of_neg_of_neg (neg_neg_of_pos (by positivity)) hΔ_neg
    have hdisc_pos_Z : 0 < 4 * A ^ 3 + 27 * B ^ 2 := by exact_mod_cast hdisc_pos_R
    have hnot_lt : ¬ (4 * A ^ 3 + 27 * B ^ 2 < 0) := not_lt.mpr hdisc_pos_Z.le
    have hset_eq : {x : ℝ | 0 < realCubic E x} = Set.Ioi e₁ :=
      realCubic_pos_set_of_disc_pos A B hdisc_pos_Z he₁_root
    simp only [hnot_lt, ↓reduceIte, one_mul]
    unfold realPeriod realPosLocus
    rw [hset_eq]
    exact hint_Ioi
  · -- Two real components (`0 < q_r`):
    have hΔ_pos : 0 < dmr := hΔ_pos_of_q hq_pos
    have hdisc_neg_R : ((4 * A ^ 3 + 27 * B ^ 2 : ℤ) : ℝ) < 0 := by
      rw [h4A3_27B2]
      exact mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) hΔ_pos
    have hdisc_neg_Z : 4 * A ^ 3 + 27 * B ^ 2 < 0 := by exact_mod_cast hdisc_neg_R
    obtain ⟨_, _, k_re, hk_re⟩ := im_XE_and_YE_midline_of_pos_q hω₁ hq_pos hq1 hq_eq 0
    let c_mid : ℂ := I * (ω₁ : ℂ) * (τ.im : ℂ) / 2
    let z_mid : ℝ → ℂ := fun t ↦ (t : ℂ) + c_mid
    let f₂ : ℝ → ℝ := fun t ↦ (XE ω₁ (q_r : ℂ) (z_mid t)).re
    let f₂' : ℝ → ℝ := fun t ↦ 2 * (YE ω₁ (q_r : ℂ) (z_mid t)).re
    have hτ_decomp : (τ : ℂ) = (k_re : ℂ) + I * (τ.im : ℂ) := by
      apply Complex.ext
      · simpa using hk_re
      · simp
    have h2c_mid : 2 * c_mid = (-(k_re : ℂ)) * (ω₁ : ℂ) + (ω₁ : ℂ) * (τ : ℂ) := by
      dsimp [c_mid]; rw [hτ_decomp]; ring
    have hz_mid_im : ∀ t : ℝ, (z_mid t).im = ω₁ * (τ : ℂ).im / 2 := by
      intro t; dsimp [z_mid, c_mid]; simp [Complex.div_ofNat_im]
    have hz_mid_not_Λ : ∀ t : ℝ, z_mid t ∉ Λ :=
      fun t ↦ him_half_not_int (hz_mid_im t)
    have h2z_mid_0_Λ : 2 * z_mid 0 ∈ Λ :=
      ⟨-k_re, 1, by dsimp [z_mid]; simp [h2c_mid]⟩
    have h2z_mid_half_Λ : 2 * z_mid (ω₁ / 2) ∈ Λ :=
      ⟨1 - k_re, 1, by dsimp [z_mid]; push_cast; linear_combination h2c_mid⟩
    have h2z_mid_not_Λ : ∀ {t : ℝ}, t ∈ s₁ → 2 * z_mid t ∉ Λ := by
      intro t ht hmem
      have hsub : 2 * z_mid t - 2 * z_mid 0 ∈ Λ := sub_mem_periodLattice hmem h2z_mid_0_Λ
      have heq : 2 * z_mid t - 2 * z_mid 0 = ((2 * t : ℝ) : ℂ) := by
        dsimp [z_mid]; push_cast; ring
      rw [heq] at hsub
      exact hreal_not_Λ (by linarith [ht.1]) (by linarith [ht.2]) hsub
    have hf₂_c : ∀ t : ℝ, XE ω₁ q (z_mid t) = (f₂ t : ℂ) := by
      intro t
      rw [hq_eq]
      exact Complex.ext rfl (im_XE_and_YE_midline_of_pos_q hω₁ hq_pos hq1 hq_eq t).1
    have hy₂_c : ∀ t : ℝ, YE ω₁ q (z_mid t) = ((YE ω₁ (q_r : ℂ) (z_mid t)).re : ℂ) := by
      intro t
      rw [hq_eq]
      exact Complex.ext rfl (im_XE_and_YE_midline_of_pos_q hω₁ hq_pos hq1 hq_eq t).2.1
    have hf₂_0_root : (f₂ 0) ^ 3 + (A : ℝ) * (f₂ 0) + (B : ℝ) = 0 := by
      have hc := hroot_of_half (hz_mid_not_Λ 0) h2z_mid_0_Λ
      rw [hf₂_c 0] at hc
      exact_mod_cast hc
    have hf₂_half_root : (f₂ (ω₁ / 2)) ^ 3 + (A : ℝ) * (f₂ (ω₁ / 2)) + (B : ℝ) = 0 := by
      have hc := hroot_of_half (hz_mid_not_Λ (ω₁ / 2)) h2z_mid_half_Λ
      rw [hf₂_c (ω₁ / 2)] at hc
      exact_mod_cast hc
    have hf₂_inj : Set.InjOn f₂ (Set.Icc (0 : ℝ) (ω₁ / 2)) := by
      intro t₁ ht₁ t₂ ht₂ heq
      by_contra hne
      have heqC : XE ω₁ q (z_mid t₁) = XE ω₁ q (z_mid t₂) := by
        rw [hf₂_c t₁, hf₂_c t₂, heq]
      rcases XE_eq_implies_add_or_sub_mem_periodLattice hω₁ τ
        (hz_mid_not_Λ t₁) (hz_mid_not_Λ t₂) heqC with hadd | hsub
      · have hdiff : (z_mid t₁ + z_mid t₂) - 2 * z_mid 0 ∈ Λ :=
          sub_mem_periodLattice hadd h2z_mid_0_Λ
        have hc : (z_mid t₁ + z_mid t₂) - 2 * z_mid 0 = ((t₁ + t₂ : ℝ) : ℂ) := by
          dsimp [z_mid]; push_cast; ring
        rw [hc] at hdiff
        have hpos_sum : 0 < t₁ + t₂ := by
          rcases lt_or_gt_of_ne hne with hlt | hgt <;> linarith [ht₁.1, ht₂.1]
        have hlt_sum : t₁ + t₂ < ω₁ := by
          rcases lt_or_gt_of_ne hne with hlt | hgt <;> linarith [ht₁.2, ht₂.2]
        exact hreal_not_Λ hpos_sum hlt_sum hdiff
      · rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hneg := neg_mem_periodLattice hsub
          have hc : -(z_mid t₁ - z_mid t₂) = ((t₂ - t₁ : ℝ) : ℂ) := by
            dsimp [z_mid]; push_cast; ring
          rw [hc] at hneg
          exact hreal_not_Λ (by linarith) (by linarith [ht₁.1, ht₂.2]) hneg
        · have hc : z_mid t₁ - z_mid t₂ = ((t₁ - t₂ : ℝ) : ℂ) := by
            dsimp [z_mid]; push_cast; ring
          rw [hc] at hsub
          exact hreal_not_Λ (by linarith) (by linarith [ht₂.1, ht₁.2]) hsub
    have hf₂_ne_f₁_axis : ∀ (t : ℝ) {u : ℝ}, u ∈ Set.Ioc (0 : ℝ) (ω₁ / 2) → f₂ t ≠ f₁ u := by
      intro t u hu heq
      have heqC : XE ω₁ q (z_mid t) = XE ω₁ q (u : ℂ) := by
        rw [hf₂_c t, hq_eq]
        exact Complex.ext heq (by simpa using (im_XE_and_YE_ofReal hω₁ hq1 u).1.symm)
      rcases XE_eq_implies_add_or_sub_mem_periodLattice hω₁ τ
        (hz_mid_not_Λ t) (hf₁_not_Λ hu) heqC with hadd | hsub
      · exact him_half_not_int (by
          have h := hz_mid_im t; dsimp [z_mid] at h ⊢; simpa using h) hadd
      · exact him_half_not_int (by
          have h := hz_mid_im t; dsimp [z_mid] at h ⊢; simpa using h) hsub
    have hf₂_lt_e₁ : ∀ t : ℝ, f₂ t < e₁ := by
      intro t
      have hne_e₁ : f₂ t ≠ e₁ := hf₂_ne_f₁_axis t ⟨by linarith, le_rfl⟩
      by_contra hge
      push Not at hge
      have hgt : e₁ < f₂ t := lt_of_le_of_ne hge hne_e₁.symm
      have hmem : f₂ t ∈ f₁ '' s₁ := by rw [hf₁_image]; exact hgt
      obtain ⟨u, hu, hfu⟩ := hmem
      exact hf₂_ne_f₁_axis t ⟨hu.1, hu.2.le⟩ hfu.symm
    have h0_ne_half : f₂ 0 ≠ f₂ (ω₁ / 2) :=
      fun h ↦ (by linarith : (0 : ℝ) ≠ ω₁ / 2)
        (hf₂_inj ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ h)
    have hcubic_factor_R : ∀ x : ℝ,
        x ^ 3 + (A : ℝ) * x + (B : ℝ) = (x - e₁) * (x - f₂ 0) * (x - f₂ (ω₁ / 2)) :=
      cubic_factor_of_three_distinct_roots
        (hf₂_lt_e₁ 0).ne' (hf₂_lt_e₁ (ω₁ / 2)).ne' h0_ne_half
        he₁_root hf₂_0_root hf₂_half_root
    set e_lo : ℝ := min (f₂ 0) (f₂ (ω₁ / 2))
    set e_hi : ℝ := max (f₂ 0) (f₂ (ω₁ / 2))
    have helo_lt_ehi : e_lo < e_hi := by
      dsimp [e_lo, e_hi]
      rcases lt_or_gt_of_ne h0_ne_half with h | h
      · rwa [min_eq_left h.le, max_eq_right h.le]
      · rwa [min_eq_right h.le, max_eq_left h.le]
    have hehi_lt_e₁ : e_hi < e₁ := max_lt (hf₂_lt_e₁ 0) (hf₂_lt_e₁ (ω₁ / 2))
    have hf₂_cont : ContinuousOn f₂ (Set.Icc (0 : ℝ) (ω₁ / 2)) := by
      have hdiff_on : DifferentiableOn ℂ (XE ω₁ q) Λᶜ := differentiableOn_XE hω₁ τ
      rw [hq_eq] at hdiff_on
      have hzm_cont : Continuous z_mid := by dsimp [z_mid]; fun_prop
      refine Complex.continuous_re.comp_continuousOn
        (hdiff_on.continuousOn.comp hzm_cont.continuousOn fun t _ ↦ hz_mid_not_Λ t)
    have hf₂_image : f₂ '' s₁ = Set.Ioo e_lo e_hi := by
      ext y
      constructor
      · rintro ⟨t, ht, rfl⟩
        have ht_Icc : t ∈ Set.Icc (0 : ℝ) (ω₁ / 2) := ⟨ht.1.le, ht.2.le⟩
        have h0_Icc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (ω₁ / 2) := ⟨le_rfl, by linarith⟩
        have hhalf_Icc : ω₁ / 2 ∈ Set.Icc (0 : ℝ) (ω₁ / 2) := ⟨by linarith, le_rfl⟩
        rcases lt_or_gt_of_ne h0_ne_half with h0_lt | hhalf_lt
        · have helo_eq : e_lo = f₂ 0 := min_eq_left h0_lt.le
          have hehi_eq : e_hi = f₂ (ω₁ / 2) := max_eq_right h0_lt.le
          rw [Set.mem_Ioo, helo_eq, hehi_eq]
          refine ⟨?_, ?_⟩
          · by_contra hle; push Not at hle
            rcases eq_or_lt_of_le hle with heq | hlt
            · exact ht.1.ne' (hf₂_inj ht_Icc h0_Icc heq)
            · obtain ⟨t₀, ht₀, ht₀_eq⟩ := intermediate_value_Icc ht.2.le
                (hf₂_cont.mono (Set.Icc_subset_Icc_left ht.1.le))
                ⟨hlt.le, h0_lt.le⟩
              have h0_eq : t₀ = 0 :=
                hf₂_inj ⟨le_trans ht.1.le ht₀.1, ht₀.2⟩ h0_Icc ht₀_eq
              linarith [ht.1, ht₀.1]
          · by_contra hge; push Not at hge
            rcases eq_or_lt_of_le hge with heq | hgt
            · exact ht.2.ne (hf₂_inj ht_Icc hhalf_Icc heq.symm)
            · obtain ⟨t₀, ht₀, ht₀_eq⟩ := intermediate_value_Icc ht.1.le
                (hf₂_cont.mono (Set.Icc_subset_Icc_right ht.2.le))
                ⟨h0_lt.le, hgt.le⟩
              have hhalf_eq : t₀ = ω₁ / 2 :=
                hf₂_inj ⟨ht₀.1, le_trans ht₀.2 ht.2.le⟩ hhalf_Icc ht₀_eq
              linarith [ht.2, ht₀.2]
        · have helo_eq : e_lo = f₂ (ω₁ / 2) := min_eq_right hhalf_lt.le
          have hehi_eq : e_hi = f₂ 0 := max_eq_left hhalf_lt.le
          rw [Set.mem_Ioo, helo_eq, hehi_eq]
          refine ⟨?_, ?_⟩
          · by_contra hle; push Not at hle
            rcases eq_or_lt_of_le hle with heq | hlt
            · exact ht.2.ne (hf₂_inj ht_Icc hhalf_Icc heq)
            · obtain ⟨t₀, ht₀, ht₀_eq⟩ := intermediate_value_Icc' ht.1.le
                (hf₂_cont.mono (Set.Icc_subset_Icc_right ht.2.le))
                ⟨hlt.le, hhalf_lt.le⟩
              have hhalf_eq : t₀ = ω₁ / 2 :=
                hf₂_inj ⟨ht₀.1, le_trans ht₀.2 ht.2.le⟩ hhalf_Icc ht₀_eq
              linarith [ht.2, ht₀.2]
          · by_contra hge; push Not at hge
            rcases eq_or_lt_of_le hge with heq | hgt
            · exact ht.1.ne' (hf₂_inj ht_Icc h0_Icc heq.symm)
            · obtain ⟨t₀, ht₀, ht₀_eq⟩ := intermediate_value_Icc' ht.2.le
                (hf₂_cont.mono (Set.Icc_subset_Icc_left ht.1.le))
                ⟨hhalf_lt.le, hgt.le⟩
              have h0_eq : t₀ = 0 :=
                hf₂_inj ⟨le_trans ht.1.le ht₀.1, ht₀.2⟩ h0_Icc ht₀_eq
              linarith [ht.1, ht₀.1]
      · intro hy
        rcases lt_or_gt_of_ne h0_ne_half with h0_lt | hhalf_lt
        · have helo_eq : e_lo = f₂ 0 := min_eq_left h0_lt.le
          have hehi_eq : e_hi = f₂ (ω₁ / 2) := max_eq_right h0_lt.le
          rw [Set.mem_Ioo, helo_eq, hehi_eq] at hy
          obtain ⟨t₀, ht₀, ht₀_eq⟩ := intermediate_value_Icc (by linarith : (0 : ℝ) ≤ ω₁ / 2)
            hf₂_cont ⟨hy.1.le, hy.2.le⟩
          have hne0 : t₀ ≠ 0 := fun h ↦ by subst h; linarith [hy.1]
          have hneh : t₀ ≠ ω₁ / 2 := fun h ↦ by subst h; linarith [hy.2]
          exact ⟨t₀, ⟨lt_of_le_of_ne ht₀.1 hne0.symm, lt_of_le_of_ne ht₀.2 hneh⟩, ht₀_eq⟩
        · have helo_eq : e_lo = f₂ (ω₁ / 2) := min_eq_right hhalf_lt.le
          have hehi_eq : e_hi = f₂ 0 := max_eq_left hhalf_lt.le
          rw [Set.mem_Ioo, helo_eq, hehi_eq] at hy
          obtain ⟨t₀, ht₀, ht₀_eq⟩ := intermediate_value_Icc' (by linarith : (0 : ℝ) ≤ ω₁ / 2)
            hf₂_cont ⟨hy.1.le, hy.2.le⟩
          have hne0 : t₀ ≠ 0 := fun h ↦ by subst h; linarith [hy.2]
          have hneh : t₀ ≠ ω₁ / 2 := fun h ↦ by subst h; linarith [hy.1]
          exact ⟨t₀, ⟨lt_of_le_of_ne ht₀.1 hne0.symm, lt_of_le_of_ne ht₀.2 hneh⟩, ht₀_eq⟩
    have hf₂_deriv : ∀ t ∈ s₁, HasDerivWithinAt f₂ (f₂' t) s₁ t := by
      intro t _
      have hdC : HasDerivAt (XE ω₁ (q_r : ℂ)) (2 * YE ω₁ (q_r : ℂ) (z_mid t)) (z_mid t) := by
        rw [← hq_eq]
        exact (hasDerivAt_ZE_and_XE hω₁ τ (hz_mid_not_Λ t)).2
      have hd_re :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
          (hdC.scomp t ((Complex.ofRealCLM.hasDerivAt (x := t)).add_const c_mid))
      have hval : Complex.reCLM (Complex.ofRealCLM 1 • (2 * YE ω₁ (q_r : ℂ) (z_mid t))) = f₂' t := by
        simp [f₂']
      rw [hval] at hd_re
      exact hd_re.hasDerivWithinAt
    have hf₂_integrand : ∀ t ∈ s₁, |f₂' t| • g_int (f₂ t) = 2 := by
      intro t ht
      set y := (YE ω₁ (q_r : ℂ) (z_mid t)).re
      have hy_ne0 : y ≠ 0 := by
        intro h0
        apply hYE_ne0_of_two_not_Λ (hz_mid_not_Λ t) (h2z_mid_not_Λ ht)
        rw [hy₂_c t, show (YE ω₁ (q_r : ℂ) (z_mid t)).re = y from rfl, h0, Complex.ofReal_zero]
      have hy_sq : y ^ 2 = (f₂ t) ^ 3 + (A : ℝ) * (f₂ t) + (B : ℝ) := by
        have hc := YE_sq_eq_cubic hω₁ τ hA_τ hB_τ (hz_mid_not_Λ t)
        rw [hf₂_c t, hy₂_c t] at hc
        exact_mod_cast hc
      have hcub_eq : realCubic E (f₂ t) = (2 * |y|) ^ 2 := by
        dsimp [E]; rw [realCubic_shortWeierstrass]
        have hsq_abs : |y| ^ 2 = y ^ 2 := sq_abs y
        linarith
      have h2abs_pos : 0 < 2 * |y| := mul_pos two_pos (abs_pos.mpr hy_ne0)
      have hsqrt : Real.sqrt (realCubic E (f₂ t)) = 2 * |y| := by
        rw [hcub_eq, Real.sqrt_sq h2abs_pos.le]
      have habs_f2' : |f₂' t| = 2 * |y| := by
        dsimp [f₂', y]; rw [abs_mul, abs_of_pos two_pos]
      simp only [g_int, smul_eq_mul, hsqrt, habs_f2']
      field_simp [h2abs_pos.ne']
    have hf₂_inj_s₁ : Set.InjOn f₂ s₁ :=
      hf₂_inj.mono Set.Ioo_subset_Icc_self
    have hint_Ioo : ∫ x in Set.Ioo e_lo e_hi, g_int x = ω₁ := by
      rw [← hf₂_image, MeasureTheory.integral_image_eq_integral_abs_deriv_smul
        hs₁_meas hf₂_deriv hf₂_inj_s₁ g_int]
      calc ∫ t in s₁, |f₂' t| • g_int (f₂ t)
          = ∫ _t in s₁, (2 : ℝ) :=
            MeasureTheory.setIntegral_congr_fun hs₁_meas hf₂_integrand
        _ = ω₁ := hint_const_s₁
    have hintble_Ioo : IntegrableOn g_int (Set.Ioo e_lo e_hi) := by
      rw [← hf₂_image, MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
        hs₁_meas hf₂_deriv hf₂_inj_s₁ g_int]
      exact (integrableOn_const (hs := hs₁_fin)).congr_fun
        (fun t ht ↦ (hf₂_integrand t ht).symm) hs₁_meas
    have hprod_minmax : ∀ x : ℝ,
        (x - f₂ 0) * (x - f₂ (ω₁ / 2)) = (x - e_lo) * (x - e_hi) := by
      intro x
      dsimp [e_lo, e_hi]
      rcases le_total (f₂ 0) (f₂ (ω₁ / 2)) with h | h
      · rw [min_eq_left h, max_eq_right h]
      · rw [min_eq_right h, max_eq_left h]; ring
    have hset_eq : {x : ℝ | 0 < realCubic E x} = Set.Ioo e_lo e_hi ∪ Set.Ioi e₁ :=
      realCubic_pos_set_of_three_roots A B helo_lt_ehi hehi_lt_e₁ fun x ↦ by
        rw [hcubic_factor_R x, mul_assoc, hprod_minmax x]
    have hdisj : Disjoint (Set.Ioo e_lo e_hi) (Set.Ioi e₁) :=
      Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
        simp only [Set.mem_Ioo, Set.mem_Ioi] at hx1 hx2
        linarith
    simp only [hdisc_neg_Z, ↓reduceIte]
    unfold realPeriod realPosLocus
    rw [hset_eq, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi hintble_Ioo hintble_Ioi]
    change (∫ x in Set.Ioo e_lo e_hi, g_int x) + (∫ x in Set.Ioi e₁, g_int x) = 2 * ω₁
    rw [hint_Ioo, hint_Ioi]
    ring

/-- **Unconditional Positive Quadratic Twist With Explicit Non-Torsion Rational Point**:
For every integral short Weierstrass curve `E = shortWeierstrassCurve A B` (`4 A³ + 27 B² ≠ 0`),
there exist an integer `D > 0`, an `IsElliptic` instance on
`E_D = shortWeierstrassCurve (A * D²) (B * D³)`, and a non-torsion rational point
`P_D : E_D.toAffine.Point` (`¬ IsOfFinAddOrder P_D`), used to supply an auxiliary punctured-cover
basepoint for the Weil determinant identity `exists_compatible_torsion_tower_and_det_ellLvl`. -/
theorem exists_positive_quadratic_twist_nonTorsion (A B : ℤ)
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    ∃ (D : ℤ), 0 < D ∧
      ∃ (_ : (shortWeierstrassCurve ((A * D ^ 2 : ℤ) : ℚ) ((B * D ^ 3 : ℤ) : ℚ)).IsElliptic)
        (P_D : (shortWeierstrassCurve ((A * D ^ 2 : ℤ) : ℚ) ((B * D ^ 3 : ℤ) : ℚ)).toAffine.Point),
        ¬ IsOfFinAddOrder P_D := by
  obtain ⟨M, hM_def⟩ : ∃ M : ℤ, M = |A| + |B| + 1 := ⟨_, rfl⟩
  obtain ⟨N, hN_def⟩ : ∃ N : ℤ, N = 64 * M + 1 := ⟨_, rfl⟩
  obtain ⟨D, hD_def⟩ : ∃ D : ℤ, D = N ^ 3 + 16 * A * N + 64 * B := ⟨_, rfl⟩
  have hM_ge1 : 1 ≤ M := by
    have h1 := abs_nonneg A
    have h2 := abs_nonneg B
    rw [hM_def]; linarith
  have hN_ge : 65 ≤ N := by rw [hN_def]; linarith
  have hA_le : -|A| ≤ A ∧ A ≤ |A| := ⟨neg_abs_le A, le_abs_self A⟩
  have hB_le : -|B| ≤ B ∧ B ≤ |B| := ⟨neg_abs_le B, le_abs_self B⟩
  have hD_pos : 0 < D := by
    have hN_bound : 16 * |A| + 64 * |B| + 1 ≤ N := by
      rw [hN_def, hM_def]; linarith [abs_nonneg A, abs_nonneg B]
    have hN2_ge : N ≤ N ^ 2 := by nlinarith
    have hN3_ge : N * (16 * |A| + 64 * |B| + 1) ≤ N ^ 3 := by
      calc N * (16 * |A| + 64 * |B| + 1) ≤ N * N :=
            mul_le_mul_of_nonneg_left hN_bound (by linarith)
        _ = N ^ 2 := (sq N).symm
        _ ≤ N * N ^ 2 := by nlinarith
        _ = N ^ 3 := by ring
    have hAN : -16 * |A| * N ≤ 16 * A * N := by nlinarith [hA_le.1]
    have hBN : -64 * |B| * N ≤ 64 * B := by
      have : -64 * |B| ≤ 64 * B := by linarith [hB_le.1]
      nlinarith [abs_nonneg B]
    rw [hD_def]
    linarith
  have hD_ne0 : D ≠ 0 := hD_pos.ne'
  have hN_odd : N % 2 = 1 := by rw [hN_def]; omega
  have hD_odd : D % 2 = 1 := by
    have hN3_odd : (N ^ 3) % 2 = 1 := by
      have hN_eq : N = 2 * (32 * M) + 1 := by rw [hN_def]; ring
      rw [hN_eq]
      have : (2 * (32 * M) + 1) ^ 3 =
          2 * (4 * (32 * M) ^ 3 + 6 * (32 * M) ^ 2 + 3 * (32 * M)) + 1 := by ring
      rw [this]; omega
    have hrem : (N ^ 3 + 16 * A * N + 64 * B) % 2 = (N ^ 3) % 2 := by
      have : N ^ 3 + 16 * A * N + 64 * B = N ^ 3 + 2 * (8 * A * N + 32 * B) := by ring
      rw [this]; omega
    rw [hD_def, hrem, hN3_odd]
  obtain ⟨A_D, hAD_def⟩ : ∃ A_D : ℤ, A_D = A * D ^ 2 := ⟨_, rfl⟩
  obtain ⟨B_D, hBD_def⟩ : ∃ B_D : ℤ, B_D = B * D ^ 3 := ⟨_, rfl⟩
  let E_D := shortWeierstrassCurve (A_D : ℚ) (B_D : ℚ)
  have hΔ_D : 4 * A_D ^ 3 + 27 * B_D ^ 2 ≠ 0 := by
    have hfac : 4 * A_D ^ 3 + 27 * B_D ^ 2 = D ^ 6 * (4 * A ^ 3 + 27 * B ^ 2) := by
      rw [hAD_def, hBD_def]; ring
    rw [hfac]
    exact mul_ne_zero (pow_ne_zero 6 hD_ne0) hΔ
  have hEllD : E_D.IsElliptic := by
    constructor
    have hΔ_eq : E_D.Δ = -16 * ((4 * A_D ^ 3 + 27 * B_D ^ 2 : ℤ) : ℚ) := by
      simp only [E_D, shortWeierstrassCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
        WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      push_cast; ring
    have hne : E_D.Δ ≠ 0 := by
      rw [hΔ_eq]
      exact mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr hΔ_D)
    exact hne.isUnit
  let _ : E_D.IsElliptic := hEllD
  let x_D : ℚ := ((N * D : ℤ) : ℚ) / 4
  let y_D : ℚ := ((D ^ 2 : ℤ) : ℚ) / 8
  have hns_D : E_D.toAffine.Nonsingular x_D y_D := by
    refine (E_D.toAffine.equation_iff_nonsingular).mp ?_
    rw [WeierstrassCurve.Affine.equation_iff]
    dsimp [E_D, shortWeierstrassCurve, x_D, y_D]
    rw [hAD_def, hBD_def]
    push_cast
    have hD_Q : (D : ℚ) = (N : ℚ) ^ 3 + 16 * (A : ℚ) * (N : ℚ) + 64 * (B : ℚ) := by
      rw [hD_def]; push_cast; rfl
    apply sub_eq_zero.mp
    calc (((D : ℚ) ^ 2 / 8) ^ 2 + 0 * ((N : ℚ) * (D : ℚ) / 4) * ((D : ℚ) ^ 2 / 8) +
          0 * ((D : ℚ) ^ 2 / 8)) -
          (((N : ℚ) * (D : ℚ) / 4) ^ 3 + 0 * ((N : ℚ) * (D : ℚ) / 4) ^ 2 +
            (A : ℚ) * (D : ℚ) ^ 2 * ((N : ℚ) * (D : ℚ) / 4) + (B : ℚ) * (D : ℚ) ^ 3)
        = (D : ℚ) ^ 3 / 64 * ((D : ℚ) - ((N : ℚ) ^ 3 + 16 * (A : ℚ) * (N : ℚ) + 64 * (B : ℚ))) := by
            ring
      _ = 0 := by rw [hD_Q, sub_self, mul_zero]
  let P_D : E_D.toAffine.Point := Point.some x_D y_D hns_D
  have hgcd_pow2 : ∀ {z : ℤ} (k : ℕ), z % 2 = 1 → Int.gcd ((2 : ℤ) ^ k) z = 1 := by
    intro z k hz
    have hnd : ¬ 2 ∣ z.natAbs := by omega
    have hcop : Nat.Coprime (2 ^ k) z.natAbs :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr hnd).pow_left k
    change Nat.gcd ((2 : ℤ) ^ k).natAbs z.natAbs = 1
    have h2pow : ((2 : ℤ) ^ k).natAbs = 2 ^ k := by simp
    rw [h2pow]
    exact hcop.gcd_eq_one
  have hx_den : x_D.den = 4 := by
    have hND_odd : (N * D) % 2 = 1 := by
      rw [Int.mul_emod, hN_odd, hD_odd]; norm_num
    have hx_mk : x_D = Rat.divInt (N * D) 4 := by
      dsimp [x_D]
      simpa using (Rat.divInt_eq_div (N * D) 4).symm
    have hgcd4 : Int.gcd (4 : ℤ) (N * D) = 1 := by
      simpa using hgcd_pow2 2 hND_odd
    rw [hx_mk, Rat.den_divInt, hgcd4]
    norm_num
  have hy_den : y_D.den = 8 := by
    have hD2_odd : (D ^ 2) % 2 = 1 := by
      rw [sq, Int.mul_emod, hD_odd]; norm_num
    have hy_mk : y_D = Rat.divInt (D ^ 2) 8 := by
      dsimp [y_D]
      exact (Rat.divInt_eq_div (D ^ 2) 8).symm
    have hgcd8 : Int.gcd (8 : ℤ) (D ^ 2) = 1 := by
      simpa using hgcd_pow2 3 hD2_odd
    rw [hy_mk, Rat.den_divInt, hgcd8]
    norm_num
  have hden2 : 2 ∣ shortDen A_D B_D P_D := by
    dsimp [shortDen, P_D]
    rw [hy_den, hx_den]
  have hPD_inf : ¬ IsOfFinAddOrder P_D :=
    not_isOfFinAddOrder_of_two_dvd_shortDen A_D B_D P_D hden2
  subst hAD_def hBD_def
  exact ⟨D, hD_pos, hEllD, P_D, hPD_inf⟩

end TruthMines.UniversalBsdRegulatorAndPeriods

end
