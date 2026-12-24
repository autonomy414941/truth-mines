module

public import TruthMines.Core.NumberTheory.Analytic.Waring.MajorArcApproximation
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Singular integral decay for the Waring circle method

Changing variables by the kth power gives the genuine power density.
Its Fourier transform is bounded by splitting at the reciprocal frequency
and integrating by parts on the complementary positive interval.
-/

@[expose] public section

open MeasureTheory Set Complex
open scoped FourierTransform

namespace TruthMines.Core.NumberTheory.Analytic

/-- Exact change of variables to the power density, including the integrable
singularity at zero. -/
theorem waringIntegral_power_density {k : ℕ} (hk : 0 < k) {X : ℝ}
    (hX : 0 ≤ X) (β : ℝ) :
    waringIntegral k X β =
      ∫ y in (0 : ℝ)..X ^ k, ((1 / (k : ℝ)) * y ^ (1 / (k : ℝ) - 1)) •
        (𝐞 (β * y) : ℂ) := by
  let r : ℝ := 1 / k
  let f : ℝ → ℝ := fun x ↦ x ^ k
  let f' : ℝ → ℝ := fun x ↦ k * x ^ (k - 1)
  let g : ℝ → ℂ := fun y ↦ (r * y ^ (r - 1)) • (𝐞 (β * y) : ℂ)
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hr : r * k = 1 := by dsimp [r]; field_simp
  have hsub := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
    (a := (0 : ℝ)) (b := X) (f := f) (f' := f') (g := g)
    (continuous_id.pow k).continuousOn
    (fun x _ ↦ hasDerivAt_pow k x)
    (fun x hx ↦ by
      have hx0 : 0 ≤ x := (show 0 < x from by simpa [min_eq_left hX, max_eq_right hX] using hx.1).le
      dsimp [f']; positivity)
  have hzero : f 0 = 0 := zero_pow hk.ne'
  change (∫ x in (0 : ℝ)..X, f' x • (g ∘ f) x) = ∫ y in f 0..f X, g y at hsub
  rw [hzero] at hsub
  unfold waringIntegral
  change (∫ x in (0 : ℝ)..X, (𝐞 (β * x ^ k) : ℂ)) =
    ∫ y in (0 : ℝ)..f X, g y
  rw [← hsub]
  apply intervalIntegral.integral_congr_Ioo_of_le hX
  intro x hx
  have hx0 : 0 < x := hx.1
  have hpow : x ^ (k - 1) * (x ^ k) ^ (r - 1) = 1 := by
    rw [← Real.rpow_natCast_mul hx0.le, ← Real.rpow_natCast, ← Real.rpow_add hx0]
    have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
    rw [hcast, show (k : ℝ) - 1 + (k : ℝ) * (r - 1) = 0 by nlinarith [hr],
      Real.rpow_zero]
  change (𝐞 (β * x ^ k) : ℂ) = (k * x ^ (k - 1) : ℝ) •
    ((r * (x ^ k) ^ (r - 1)) • (𝐞 (β * x ^ k) : ℂ))
  rw [smul_smul, show (k : ℝ) * x ^ (k - 1) * (r * (x ^ k) ^ (r - 1)) = 1 by
    calc
      _ = (r * k) * (x ^ (k - 1) * (x ^ k) ^ (r - 1)) := by ring
      _ = 1 := by rw [hr, hpow, mul_one], one_smul]

private theorem intervalIntegrable_powerFourier {r : ℝ} (hr : 0 < r) (β : ℝ)
    (a b : ℝ) :
    IntervalIntegrable (fun y : ℝ ↦ (r * y ^ (r - 1)) • (𝐞 (β * y) : ℂ)) volume a b := by
  exact ((intervalIntegral.intervalIntegrable_rpow' (a := a) (b := b)
    (by linarith : -1 < r - 1)).const_mul r).smul_continuousOn
      (Real.differentiable_fourierChar.continuous.comp (continuous_const.mul continuous_id)).continuousOn

private theorem norm_powerFourier_initial {r : ℝ} (hr : 0 < r) {Y : ℝ}
    (hY : 0 ≤ Y) (β : ℝ) :
    ‖∫ y in (0 : ℝ)..Y, (r * y ^ (r - 1)) • (𝐞 (β * y) : ℂ)‖ ≤ Y ^ r := by
  refine (intervalIntegral.norm_integral_le_integral_norm hY).trans_eq ?_
  have heq : (∫ y in (0 : ℝ)..Y, ‖(r * y ^ (r - 1)) • (𝐞 (β * y) : ℂ)‖) =
      ∫ y in (0 : ℝ)..Y, r * y ^ (r - 1) := by
    apply intervalIntegral.integral_congr_Ioo_of_le hY
    intro y hy
    simp [Real.norm_eq_abs, abs_of_pos hr, abs_of_nonneg (Real.rpow_nonneg hy.1.le _)]
  rw [heq, intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
    show r - 1 + 1 = r by ring, Real.zero_rpow hr.ne', sub_zero]
  field_simp

private theorem norm_powerFourier_tail {r β : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hβ : β ≠ 0) {Y Z : ℝ} (hY : 0 < Y) (hYZ : Y ≤ Z) :
    ‖∫ y in Y..Z, (r * y ^ (r - 1)) • (𝐞 (β * y) : ℂ)‖ ≤
      2 * r * Y ^ (r - 1) / (2 * Real.pi * |β|) := by
  let c : ℂ := 2 * Real.pi * I * (β : ℂ)
  let u : ℝ → ℂ := fun y ↦ (r * y ^ (r - 1) : ℝ)
  let u' : ℝ → ℂ := fun y ↦ (r * (r - 1) * y ^ (r - 2) : ℝ)
  let v : ℝ → ℂ := fun y ↦ (𝐞 (β * y) : ℂ) / c
  let v' : ℝ → ℂ := fun y ↦ (𝐞 (β * y) : ℂ)
  have hc : c ≠ 0 := by
    dsimp [c]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero) (ofReal_ne_zero.mpr hβ)
  have hcn : ‖c‖ = 2 * Real.pi * |β| := by
    simp [c, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have hpos (y : ℝ) (hy : y ∈ uIcc Y Z) : 0 < y := by
    rw [uIcc_of_le hYZ] at hy
    exact hY.trans_le hy.1
  have hu : ContinuousOn u (uIcc Y Z) := by
    apply continuous_ofReal.comp_continuousOn
    exact continuousOn_const.mul (continuousOn_id.rpow_const fun y hy ↦
      Or.inl (hpos y hy).ne')
  have hu' : ContinuousOn u' (uIcc Y Z) := by
    apply continuous_ofReal.comp_continuousOn
    exact continuousOn_const.mul (continuousOn_id.rpow_const fun y hy ↦
      Or.inl (hpos y hy).ne')
  have hv' : Continuous v' := Real.differentiable_fourierChar.continuous.comp
    (continuous_const.mul continuous_id)
  have hv : Continuous v := hv'.div_const c
  have hdu (x : ℝ) (hx : x ∈ Ioo (min Y Z) (max Y Z)) : HasDerivAt u (u' x) x := by
    have hx' : 0 < x := hpos x (by exact ⟨hx.1.le, hx.2.le⟩)
    have h := ((Real.hasDerivAt_rpow_const (p := r - 1) (x := x)
      (Or.inl hx'.ne')).const_mul r).ofReal_comp
    convert h using 1
    · dsimp [u']
      rw [show r - 1 - 1 = r - 2 by ring]
      push_cast
      ring
  have hdv (x : ℝ) (_ : x ∈ Ioo (min Y Z) (max Y Z)) : HasDerivAt v (v' x) x := by
    have hinner : HasDerivAt (fun y : ℝ ↦ β * y) β x := by
      simpa using (hasDerivAt_id x).const_mul β
    have h := ((Real.hasDerivAt_fourierChar (β * x)).scomp x hinner).div_const c
    convert h using 1
    dsimp [v', c]
    rw [Complex.real_smul]
    field_simp
    ring
  have hu'i : IntervalIntegrable u' volume Y Z := hu'.intervalIntegrable
  have hv'i : IntervalIntegrable v' volume Y Z := hv'.intervalIntegrable Y Z
  have heq := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hu hv.continuousOn
    hdu hdv hu'i hv'i
  have hin : (∫ y in Y..Z, (r * y ^ (r - 1)) • (𝐞 (β * y) : ℂ)) =
      u Z * v Z - u Y * v Y - ∫ y in Y..Z, u' y * v y := by
    simpa [u, v', Complex.real_smul] using heq
  have hnv (y : ℝ) : ‖v y‖ = 1 / ‖c‖ := by simp [v]
  have hnu (y : ℝ) (hy : 0 ≤ y) : ‖u y‖ = r * y ^ (r - 1) := by
    simp [u, Real.norm_eq_abs, abs_of_pos hr, abs_of_nonneg (Real.rpow_nonneg hy _)]
  have hderivNorm : (∫ y in Y..Z, ‖u' y * v y‖) =
      (r * Y ^ (r - 1) - r * Z ^ (r - 1)) / ‖c‖ := by
    have hpoint : (∫ y in Y..Z, ‖u' y * v y‖) =
        ∫ y in Y..Z, (r * (1-r) / ‖c‖) * y ^ (r - 2) := by
      apply intervalIntegral.integral_congr_Ioo_of_le hYZ
      intro y hy
      have hy0 := (hY.trans hy.1).le
      have hsign : r * (r - 1) * y ^ (r - 2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hr.le
          (sub_nonpos.mpr hr1)) (Real.rpow_nonneg hy0 _)
      change ‖u' y * v y‖ = (r * (1-r) / ‖c‖) * y ^ (r - 2)
      calc
        _ = ‖u' y‖ * ‖v y‖ := norm_mul _ _
        _ = _ := by
          rw [hnv, show ‖u' y‖ = -(r * (r - 1) * y ^ (r - 2)) by
            change ‖((r * (r - 1) * y ^ (r - 2) : ℝ) : ℂ)‖ = _
            simpa only [Complex.norm_real, Real.norm_eq_abs] using abs_of_nonpos hsign]
          ring
    rw [hpoint, intervalIntegral.integral_const_mul]
    by_cases h : r = 1
    · subst r
      simp
    · rw [integral_rpow (Or.inr ⟨by intro he; apply h; linarith, fun hz ↦ (lt_irrefl 0) (hpos 0 hz)⟩),
        show r - 2 + 1 = r - 1 by ring]
      field_simp
      ring
  rw [hin]
  calc
    _ ≤ ‖u Z * v Z‖ + ‖u Y * v Y‖ + ‖∫ y in Y..Z, u' y * v y‖ :=
      (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    _ ≤ ‖u Z * v Z‖ + ‖u Y * v Y‖ + ∫ y in Y..Z, ‖u' y * v y‖ :=
      add_le_add_right (intervalIntegral.norm_integral_le_integral_norm hYZ) _
    _ = _ := by
      rw [hderivNorm, norm_mul, norm_mul, hnv, hnv, hnu _ hY.le,
        hnu _ (hY.le.trans hYZ), ← hcn]
      ring

/-- Frequency-uniform decay, with an explicit constant independent of the cutoff. -/
theorem norm_waringIntegral_le_rpow {k : ℕ} (hk : 0 < k) {X : ℝ}
    (hX : 0 ≤ X) {β : ℝ} (hβ : β ≠ 0) :
    ‖waringIntegral k X β‖ ≤ 3 * |β| ^ (-(1 / (k : ℝ))) := by
  let r : ℝ := 1 / k
  let Y : ℝ := |β|⁻¹
  let Z : ℝ := X ^ k
  have hr : 0 < r := by dsimp [r]; positivity
  have hr1 : r ≤ 1 := by
    dsimp [r]; exact div_le_one (by exact_mod_cast hk) |>.mpr (by exact_mod_cast hk)
  have hβp : 0 < |β| := abs_pos.mpr hβ
  have hY : 0 < Y := inv_pos.mpr hβp
  have hZ : 0 ≤ Z := pow_nonneg hX _
  have hYpow : Y ^ r = |β| ^ (-r) := by
    dsimp [Y]; rw [Real.rpow_neg_eq_inv_rpow]
  have htail : 2 * r * Y ^ (r - 1) / (2 * Real.pi * |β|) ≤ 2 * Y ^ r := by
    have hp : Y ^ (r - 1) = Y ^ r * |β| := by
      rw [Real.rpow_sub hY, Real.rpow_one]
      dsimp [Y]; field_simp
    rw [hp]
    have hpi : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    apply (div_le_iff₀ (by positivity)).mpr
    have h' := mul_le_mul_of_nonneg_right
      (hr1.trans hpi) (mul_nonneg (Real.rpow_nonneg hY.le r) hβp.le)
    nlinarith
  rw [waringIntegral_power_density hk hX]
  change ‖∫ y in (0 : ℝ)..Z, (r * y ^ (r - 1)) • (𝐞 (β * y) : ℂ)‖ ≤
    3 * |β| ^ (-r)
  rw [← hYpow]
  by_cases hZY : Z ≤ Y
  · have h := (norm_powerFourier_initial hr hZ β).trans
      (Real.rpow_le_rpow hZ hZY hr.le)
    linarith [Real.rpow_nonneg hY.le r]
  · have hYZ : Y ≤ Z := le_of_lt (lt_of_not_ge hZY)
    have hi := intervalIntegrable_powerFourier hr β
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 Y) (hi Y Z)]
    have h := (norm_add_le _ _).trans
      (add_le_add (norm_powerFourier_initial hr hY.le β)
        ((norm_powerFourier_tail hr hr1 hβ hY hYZ).trans htail))
    linarith

end TruthMines.Core.NumberTheory.Analytic
