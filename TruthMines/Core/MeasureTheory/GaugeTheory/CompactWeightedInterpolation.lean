module

public import Mathlib.Analysis.Complex.Hadamard

/-!
# Weighted finite scalar interpolation for Fourier slices

The endpoint bilinear bounds at exponents 1 and 2 imply the weighted
Hausdorff–Young bound by the complex three-lines theorem. The weights are
arbitrary nonnegative finite masses. In the compact-group application they
are the cell Haar masses and the dimensions of the irreducible blocks.
-/

@[expose] public section

open Complex Finset Set
open scoped Topology ComplexConjugate

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.FourierInterpolation

private def ray (p : ℝ) (w z : ℂ) : ℂ :=
  if w = 0 then 0 else
    (w / (‖w‖ : ℂ)) * Complex.exp ((Real.log ‖w‖ : ℂ) * ((p : ℂ) * (1 - z / 2)))

private theorem differentiable_ray (p : ℝ) (w : ℂ) : Differentiable ℂ (ray p w) := by
  by_cases h : w = 0
  · change Differentiable ℂ (fun z => ray p w z)
    simp only [ray, h]
    exact differentiable_const _
  · unfold ray
    simp only [ite_eq_right h]
    fun_prop

private theorem ray_exp_re (p : ℝ) (w z : ℂ) :
    ((Real.log ‖w‖ : ℂ) * ((p : ℂ) * (1 - z / 2))).re = Real.log ‖w‖ * (p * (1 - z.re / 2)) := by
  simp [Complex.mul_re, Complex.mul_im]

private theorem norm_ray (p : ℝ) (w z : ℂ) (h : 0 < p * (1 - z.re / 2)) :
    ‖ray p w z‖ = ‖w‖ ^ (p * (1 - z.re / 2)) := by
  by_cases hw : w = 0
  · simp [ray, hw, Real.zero_rpow h.ne']
  · unfold ray
    have hr : 0 < ‖w‖ := norm_pos_iff.mpr hw
    rw [ite_eq_right hw, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le,
      div_self hr.ne', one_mul, Complex.norm_exp, ray_exp_re, Real.rpow_def_of_pos hr]

private theorem ray_at_interpolation_point (p θ : ℝ) (hpθ : p * (1 - θ / 2) = 1) (w : ℂ) :
    ray p w θ = w := by
  by_cases h : w = 0
  · simp [h, ray]
  · rw [ray, ite_eq_right h]
    have hpθC : (p : ℂ) * (1 - (θ : ℂ) / 2) = 1 := by
      exact_mod_cast hpθ
    rw [hpθC, mul_one, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.mpr h)]
    exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr h).ne')

private theorem bounded_ray (p : ℝ) (hp : 0 < p) (w z : ℂ)
    (hz : z ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1) :
    ‖ray p w z‖ ≤ Real.exp (p * |Real.log ‖w‖|) := by
  change 0 ≤ z.re ∧ z.re ≤ 1 at hz
  have h : 0 < (1 - z.re / 2) := by linarith [hz.2]
  rw [norm_ray p w z (mul_pos hp h)]
  by_cases hw : w = 0
  · simp [hw, Real.zero_rpow (mul_pos hp h).ne']
  · rw [Real.rpow_def_of_pos (norm_pos_iff.mpr hw), Real.exp_le_exp]
    calc
      _ ≤ |Real.log ‖w‖| * (p * (1 - z.re / 2)) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg hp.le h.le)
      _ ≤ |Real.log ‖w‖| * p :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hp.le (by linarith [hz.1])) (abs_nonneg _)
      _ = _ := mul_comm _ _

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private def finitePair (B : ι → κ → ℂ) (x : ι → ℂ) (y : κ → ℂ) : ℂ :=
  ∑ i, ∑ j, B i j * x i * y j

private theorem weightedFiniteStrip (B : ι → κ → ℂ) (a : ι → ℝ) (b : κ → ℝ)
    (h1 : ∀ x y, ‖finitePair B x y‖ ≤ (∑ i, a i * ‖x i‖) * (∑ j, b j * ‖y j‖))
    (h2 : ∀ x y, ‖finitePair B x y‖ ≤
      Real.sqrt (∑ i, a i * ‖x i‖^2) * Real.sqrt (∑ j, b j * ‖y j‖^2))
    (p θ : ℝ) (hp : 0 < p) (hθ : θ ∈ Set.Icc 0 1) (hparam : p * (1 - θ / 2) = 1)
    (x : ι → ℂ) (y : κ → ℂ)
    (hx : ∑ i, a i * ‖x i‖ ^ p = 1) (hy : ∑ j, b j * ‖y j‖ ^ p = 1) :
    ‖finitePair B x y‖ ≤ 1 := by
  let F (z : ℂ) := finitePair B (fun i => ray p (x i) z) (fun j => ray p (y j) z)
  have hd : Differentiable ℂ F := by
    unfold F finitePair
    apply Differentiable.fun_sum
    intro i hi
    apply Differentiable.fun_sum
    intro j hj
    have hc : Differentiable ℂ (fun _ : ℂ => B i j) := differentiable_const _
    exact (hc.mul (differentiable_ray p _)).mul (differentiable_ray p _)
  have hbd : BddAbove ((norm ∘ F) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
    refine ⟨∑ i, ∑ j, ‖B i j‖ * (Real.exp (p * |Real.log ‖x i‖|)) * (Real.exp (p * |Real.log ‖y j‖|)), ?_⟩
    rintro _ ⟨z,hz,rfl⟩
    change ‖∑ i, ∑ j, B i j * ray p (x i) z * ray p (y j) z‖ ≤ _
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => (norm_sum_le _ _).trans ?_))
    apply Finset.sum_le_sum
    intro j _
    simp only [norm_mul]
    gcongr
    · exact bounded_ray p hp (x i) z hz
    · exact bounded_ray p hp (y j) z hz
  have hleft (z : ℂ) (hz : z ∈ Complex.re ⁻¹' {0}) : ‖F z‖ ≤ 1 := by
    change z.re = 0 at hz
    have he (w : ℂ) : ‖ray p w z‖ = ‖w‖^p := by
      rw [norm_ray p w z (by rw [hz]; simpa using hp), hz]
      ring_nf
    simpa only [F, he, hx, hy, mul_one] using h1 (fun i => ray p (x i) z) (fun j => ray p (y j) z)
  have hright (z : ℂ) (hz : z ∈ Complex.re ⁻¹' {1}) : ‖F z‖ ≤ 1 := by
    change z.re = 1 at hz
    have he (w : ℂ) : ‖ray p w z‖^2 = ‖w‖^p := by
      rw [norm_ray p w z (by rw [hz]; linarith), ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), hz]
      congr 1; ring
    simpa only [F, he, hx, hy, Real.sqrt_one, mul_one] using h2 (fun i => ray p (x i) z) (fun j => ray p (y j) z)
  have h := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁' F (z := (θ : ℂ))
    (show (θ : ℂ) ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1 from hθ)
    hd.diffContOnCl hbd hleft hright
  simpa only [F, ray_at_interpolation_point p θ hparam, Real.one_rpow, mul_one] using h


private theorem weighted_power_nonneg {α : Type*} [Fintype α] (a : α → ℝ) (ha : ∀ i, 0 ≤ a i)
    (p : ℝ) (x : α → ℂ) : 0 ≤ ∑ i, a i * ‖x i‖^p :=
  Finset.sum_nonneg (fun i _ => mul_nonneg (ha i) (Real.rpow_nonneg (norm_nonneg _) _))

private theorem weighted_one_zero {α : Type*} [Fintype α] (a : α → ℝ) (ha : ∀ i, 0 ≤ a i)
    (p : ℝ) (x : α → ℂ) (hx : ∑ i, a i * ‖x i‖^p = 0) : ∑ i, a i * ‖x i‖ = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  have hh := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => mul_nonneg (ha j) (Real.rpow_nonneg (norm_nonneg _) _))).mp hx i hi
  rcases mul_eq_zero.mp hh with ha0 | hr
  · rw [ha0, zero_mul]
  · have h0 : ‖x i‖ = 0 := by
      by_contra h
      exact (Real.rpow_pos_of_pos (norm_pos_iff.mpr (fun hx => h (by simp [hx]))) _).ne' hr
    rw [h0, mul_zero]

private theorem scale_weighted_power {α : Type*} [Fintype α] (a : α → ℝ) (p t : ℝ)
    (ht : 0 ≤ t) (x : α → ℂ) :
    (∑ i, a i * ‖(t : ℂ) * x i‖^p) = t^p * (∑ i, a i * ‖x i‖^p) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht, Real.mul_rpow ht (norm_nonneg _)]
  ring

private theorem finitePair_scale (B : ι → κ → ℂ) (x : ι → ℂ) (y : κ → ℂ) (u v : ℂ) :
    finitePair B (fun i => u*x i) (fun j => v*y j) = (u*v) * finitePair B x y := by
  simp only [finitePair, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  ring

private theorem weightedFiniteBilinearInterpolation (B : ι → κ → ℂ) (a : ι → ℝ) (b : κ → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (h1 : ∀ x y, ‖finitePair B x y‖ ≤ (∑ i, a i * ‖x i‖) * (∑ j, b j * ‖y j‖))
    (h2 : ∀ x y, ‖finitePair B x y‖ ≤
      Real.sqrt (∑ i, a i * ‖x i‖^2) * Real.sqrt (∑ j, b j * ‖y j‖^2))
    (p θ : ℝ) (hp : 0 < p) (hθ : θ ∈ Set.Icc 0 1) (hparam : p * (1 - θ / 2) = 1)
    (x : ι → ℂ) (y : κ → ℂ) :
    ‖finitePair B x y‖ ≤ (∑ i, a i * ‖x i‖ ^ p) ^ p⁻¹ * (∑ j, b j * ‖y j‖ ^ p) ^ p⁻¹ := by
  let A := ∑ i, a i * ‖x i‖^p
  let B' := ∑ j, b j * ‖y j‖^p
  change ‖finitePair B x y‖ ≤ A ^ p⁻¹ * B' ^ p⁻¹
  have hA0 : 0 ≤ A := weighted_power_nonneg a ha p x
  have hB0 : 0 ≤ B' := weighted_power_nonneg b hb p y
  have hpi : 0 < p⁻¹ := inv_pos.mpr hp
  rcases hA0.eq_or_lt with hAz | hAp
  · rw [← hAz, Real.zero_rpow hpi.ne', zero_mul]
    have hh := h1 x y
    rwa [weighted_one_zero a ha p x hAz.symm, zero_mul] at hh
  rcases hB0.eq_or_lt with hBz | hBp
  · rw [← hBz, Real.zero_rpow hpi.ne', mul_zero]
    have hh := h1 x y
    rwa [weighted_one_zero b hb p y hBz.symm, mul_zero] at hh
  let X := A ^ p⁻¹
  let Y := B' ^ p⁻¹
  have hX : 0 < X := Real.rpow_pos_of_pos hAp _
  have hY : 0 < Y := Real.rpow_pos_of_pos hBp _
  have hpow {u : ℝ} (hu : 0 < u) : ((u ^ p⁻¹)⁻¹) ^ p * u = 1 := by
    rw [← Real.inv_rpow hu.le, ← Real.rpow_mul (inv_nonneg.mpr hu.le), inv_mul_cancel₀ hp.ne',
      Real.rpow_one, inv_mul_cancel₀ hu.ne']
  have hx : (∑ i, a i * ‖((X⁻¹ : ℝ) : ℂ) * x i‖ ^ p) = 1 := by
    rw [scale_weighted_power a p _ (inv_nonneg.mpr hX.le)]
    exact hpow hAp
  have hy : (∑ j, b j * ‖((Y⁻¹ : ℝ) : ℂ) * y j‖ ^ p) = 1 := by
    rw [scale_weighted_power b p _ (inv_nonneg.mpr hY.le)]
    exact hpow hBp
  have hh := weightedFiniteStrip B a b h1 h2 p θ hp hθ hparam _ _ hx hy
  rw [finitePair_scale, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr hX.le), Real.norm_of_nonneg (inv_nonneg.mpr hY.le)] at hh
  change ‖finitePair B x y‖ ≤ X * Y
  calc
    _ = (X*Y) * (X⁻¹ * Y⁻¹ * ‖finitePair B x y‖) := by field_simp
    _ ≤ (X*Y) * 1 := mul_le_mul_of_nonneg_left hh (mul_nonneg hX.le hY.le)
    _ = _ := mul_one _


def finiteTransform (B : ι → κ → ℂ) (x : ι → ℂ) (j : κ) : ℂ :=
  ∑ i, B i j * x i

private theorem finitePair_weightedColumn (B : ι → κ → ℂ) (b : κ → ℝ)
    (x : ι → ℂ) (y : κ → ℂ) :
    finitePair (fun i j => (b j : ℂ) * B i j) x y =
      ∑ j, (b j : ℂ) * (finiteTransform B x j * y j) := by
  rw [finitePair, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [finiteTransform, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

private theorem weightedFiniteHausdorffYoung_of_theta (B : ι → κ → ℂ) (a : ι → ℝ) (b : κ → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (h1 : ∀ (x : ι → ℂ) (y : κ → ℂ), ‖∑ j, (b j : ℂ) * (finiteTransform B x j * y j)‖ ≤
      (∑ i, a i * ‖x i‖) * (∑ j, b j * ‖y j‖))
    (h2 : ∀ (x : ι → ℂ) (y : κ → ℂ), ‖∑ j, (b j : ℂ) * (finiteTransform B x j * y j)‖ ≤
      Real.sqrt (∑ i, a i * ‖x i‖^2) * Real.sqrt (∑ j, b j * ‖y j‖^2))
    (p q θ : ℝ) (hp : 0 < p) (hq : 2 ≤ q) (hqP : (q-1)*p=q) (hθ : θ ∈ Set.Icc 0 1)
    (hparam : p * (1 - θ / 2) = 1) (x : ι → ℂ) :
    (∑ j, b j * ‖finiteTransform B x j‖ ^ q) ^ q⁻¹ ≤ (∑ i, a i * ‖x i‖ ^ p) ^ p⁻¹ := by
  let z := finiteTransform B x
  let y (j : κ) := (star (z j)) * ((‖z j‖^(q-2) : ℝ) : ℂ)
  let T := ∑ i, a i * ‖x i‖ ^ p
  let U := ∑ j, b j * ‖z j‖ ^ q
  change U ^ q⁻¹ ≤ T ^ p⁻¹
  have hU : 0 ≤ U := weighted_power_nonneg b hb q z
  have hq0 : 0 < q := by linarith
  rcases hU.eq_or_lt with hUz | hUp
  · rw [← hUz, Real.zero_rpow (inv_pos.mpr hq0).ne']
    exact Real.rpow_nonneg (weighted_power_nonneg a ha p x) _
  have hy (j : κ) : ‖y j‖^p = ‖z j‖^q := by
    by_cases hj : z j = 0
    · simp [y, hj, Real.zero_rpow hp.ne', Real.zero_rpow hq0.ne']
    · have hr : 0 < ‖z j‖ := norm_pos_iff.mpr hj
      change ‖star (z j) * ((‖z j‖ ^ (q-2) : ℝ) : ℂ)‖^p = _
      rw [norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hr.le _)]
      nth_rw 1 [← Real.rpow_one ‖z j‖]
      rw [← Real.rpow_add hr 1 (q-2), ← Real.rpow_mul hr.le]
      congr 1
      nlinarith [hqP]
  have hpairs (j : κ) : z j * y j = ((‖z j‖^q : ℝ) : ℂ) := by
    by_cases hj : z j = 0
    · simp [hj, Real.zero_rpow hq0.ne']
    · have hr : 0 < ‖z j‖ := norm_pos_iff.mpr hj
      change z j * (conj (z j) * _) = _
      rw [← mul_assoc, Complex.mul_conj, ← Complex.ofReal_mul, ← Complex.sq_norm,
        ← Real.rpow_natCast, ← Real.rpow_add hr]
      congr 2
      norm_num
  have hB := weightedFiniteBilinearInterpolation (fun i j => (b j : ℂ) * B i j) a b ha hb
    (fun x y => by simpa only [finitePair_weightedColumn] using h1 x y)
    (fun x y => by simpa only [finitePair_weightedColumn] using h2 x y)
    p θ hp hθ hparam x y
  rw [finitePair_weightedColumn] at hB
  change ‖∑ j, (b j : ℂ) * (z j * y j)‖ ≤ T ^ p⁻¹ * (∑ j, b j * ‖y j‖ ^ p) ^ p⁻¹ at hB
  simp only [hy, hpairs, ← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs] at hB
  change |U| ≤ T ^ p⁻¹ * U ^ p⁻¹ at hB
  rw [abs_of_nonneg hU] at hB
  have hi : q⁻¹ = 1 - p⁻¹ := by
    field_simp [hp.ne', hq0.ne']
    nlinarith [hqP]
  rw [hi, Real.rpow_sub hUp, Real.rpow_one]
  exact (div_le_iff₀ (Real.rpow_pos_of_pos hUp _)).2 hB

/-- Weighted finite Hausdorff–Young, with the conjugate exponent determined by p.
Nonnegative weights allow zero-mass fibres. -/
theorem weightedFiniteHausdorffYoung (B : ι → κ → ℂ) (a : ι → ℝ) (b : κ → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (h1 : ∀ (x : ι → ℂ) (y : κ → ℂ), ‖∑ j, (b j : ℂ) * (finiteTransform B x j * y j)‖ ≤
      (∑ i, a i * ‖x i‖) * (∑ j, b j * ‖y j‖))
    (h2 : ∀ (x : ι → ℂ) (y : κ → ℂ), ‖∑ j, (b j : ℂ) * (finiteTransform B x j * y j)‖ ≤
      Real.sqrt (∑ i, a i * ‖x i‖^2) * Real.sqrt (∑ j, b j * ‖y j‖^2))
    (p : ℝ) (hp : 1 < p) (hp₂ : p ≤ 2) (x : ι → ℂ) :
    let q := p / (p - 1)
    (∑ j, b j * ‖finiteTransform B x j‖ ^ q) ^ q⁻¹ ≤ (∑ i, a i * ‖x i‖ ^ p) ^ p⁻¹ := by
  intro q
  let θ := 2 * (1 - p⁻¹)
  have hp0 : 0 < p := by linarith
  have hp₁ : 0 < p - 1 := sub_pos.mpr hp
  have hq : 2 ≤ q := (le_div_iff₀ hp₁).2 (by linarith)
  have hqP : (q - 1) * p = q := by dsimp [q]; field_simp; ring
  have hθ : θ ∈ Set.Icc 0 1 := by
    constructor
    · have hInv : p⁻¹ ≤ 1 := by
        simpa only [one_div, div_one] using one_div_le_one_div_of_le (by norm_num : 0 < (1 : ℝ)) hp.le
      dsimp [θ]; linarith
    · have hInv : (2 : ℝ)⁻¹ ≤ p⁻¹ := inv_le_inv₀ (by positivity) hp0 |>.mpr hp₂
      dsimp [θ]; norm_num at hInv; linarith
  have hparam : p * (1 - θ / 2) = 1 := by dsimp [θ]; field_simp; ring
  exact weightedFiniteHausdorffYoung_of_theta B a b ha hb h1 h2 p q θ hp0 hq hqP hθ hparam x

end TruthMines.Core.MeasureTheory.GaugeTheory.FourierInterpolation
