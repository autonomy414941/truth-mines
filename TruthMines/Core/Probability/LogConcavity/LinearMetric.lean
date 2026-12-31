module

public import TruthMines.Core.Probability.LogConcavity.Normalized
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# The Brascamp–Lieb bound in an anisotropic quadratic metric

The constant-curvature theorem is transferred by an arbitrary invertible
linear coordinate map, including the actual determinant in the Boltzmann
measure. This is the fixed positive-definite matrix version needed for a
preconditioned score on a finite-dimensional transverse subspace.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ProbabilityTheory

noncomputable section

namespace TruthMines.Core.Probability.LogConcavity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Pushforward of the actual Boltzmann density under an invertible
linear coordinate map, including the Jacobian correction. -/
theorem map_expPotentialMeasure_linearEquiv (A : E ≃L[ℝ] E) {V : E → ℝ} (hV : Continuous V) :
    (expPotentialMeasure V).map A =
      expPotentialMeasure (fun y ↦ V (A.symm y) + Real.log |LinearMap.det A.toLinearEquiv.toLinearMap|) := by
  let d := LinearMap.det A.toLinearEquiv.toLinearMap
  have hd : d ≠ 0 := (A.toLinearEquiv.isUnit_det').ne_zero
  have hp : 0 < |d| := abs_pos.mpr hd
  have hmap : Measure.map A (volume : Measure E) = ENNReal.ofReal |d⁻¹| • volume :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume hd
  ext s hs
  rw [Measure.map_apply A.continuous.measurable hs, expPotentialMeasure,
    withDensity_apply _ (A.continuous.measurable hs)]
  rw [expPotentialMeasure, withDensity_apply _ hs]
  have hbase : Measurable (fun y ↦ ENNReal.ofReal (Real.exp (-V (A.symm y)))) := by fun_prop
  calc
    _ = ∫⁻ y in s, ENNReal.ofReal (Real.exp (-V (A.symm y))) ∂(Measure.map A volume) := by
      rw [setLIntegral_map hs hbase A.continuous.measurable]
      simp only [ContinuousLinearEquiv.symm_apply_apply]
    _ = ∫⁻ y in s, ENNReal.ofReal |d⁻¹| * ENNReal.ofReal (Real.exp (-V (A.symm y))) := by
      rw [hmap, setLIntegral_smul_measure]
      exact (lintegral_const_mul _ hbase).symm
    _ = _ := by
      apply lintegral_congr
      intro y
      rw [← ENNReal.ofReal_mul (abs_nonneg _)]
      congr 1
      change |d⁻¹| * Real.exp (-V (A.symm y)) = Real.exp (-(V (A.symm y) + Real.log |d|))
      rw [abs_inv, neg_add, Real.exp_add, Real.exp_neg (Real.log |d|), Real.exp_log hp]
      ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem fderiv_comp_linear {f : E → ℝ} (hf : Differentiable ℝ f) (B : E →L[ℝ] E) :
    fderiv ℝ (f ∘ B) = fun y ↦ (fderiv ℝ f (B y)).comp B :=
  funext fun y ↦ ((hf (B y)).hasFDerivAt.comp y B.hasFDerivAt).fderiv

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem hessian_comp_linear {f : E → ℝ} (hf : Differentiable ℝ f)
    (hf₂ : Differentiable ℝ (fderiv ℝ f)) (B : E →L[ℝ] E) (y v : E) :
    fderiv ℝ (fderiv ℝ (f ∘ B)) y v = ((fderiv ℝ (fderiv ℝ f) (B y)) (B v)).comp B := by
  rw [fderiv_comp_linear hf B]
  have h₁ := (hf₂ (B y)).hasFDerivAt.comp y B.hasFDerivAt
  have h₂ := h₁.clm_comp (hasFDerivAt_const B y)
  have he : (fun z ↦ (fderiv ℝ f ∘ B) z |>.comp B) = (fun z ↦ (fderiv ℝ f (B z)).comp B) := by funext z; rfl
  rw [he] at h₂
  rw [h₂.fderiv]
  ext u
  simp [ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply]

private theorem brascampLieb_metric_aux {V f : E → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (A : E ≃L[ℝ] E) (hV : ContDiff ℝ 2 V)
    (hH : ∀ x v : E, ρ * ‖A v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ V) x v v)
    (hf : ContDiff ℝ 2 f) {K M : ℝ≥0}
    (hK : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ K) (hM : ∀ x, ‖fderiv ℝ f x‖ ≤ M)
    [IsProbabilityMeasure (expPotentialMeasure V)] :
    Var[f; expPotentialMeasure V] ≤
      (∫ x, ‖(fderiv ℝ f x).comp A.symm.toContinuousLinearMap‖ ^ 2 ∂expPotentialMeasure V) / ρ := by
  let B := A.symm.toContinuousLinearMap
  let W (y : E) := V (A.symm y) + Real.log |LinearMap.det A.toLinearEquiv.toLinearMap|
  let F : E → ℝ := f ∘ B
  have hW : ContDiff ℝ 2 W := (hV.comp B.contDiff).add contDiff_const
  have hF : ContDiff ℝ 2 F := hf.comp B.contDiff
  have hVD : Differentiable ℝ V := hV.differentiable (by norm_num)
  have hfD : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hVD₂ : Differentiable ℝ (fderiv ℝ V) := by
    have hc : ContDiff ℝ (1 + 1) V := hV
    exact (contDiff_succ_iff_fderiv.mp hc).2.2.differentiable (by norm_num)
  have hfD₂ : Differentiable ℝ (fderiv ℝ f) := by
    have hc : ContDiff ℝ (1 + 1) f := hf
    exact (contDiff_succ_iff_fderiv.mp hc).2.2.differentiable (by norm_num)
  have hWD : fderiv ℝ W = fderiv ℝ (V ∘ B) := funext fun y ↦
    (((hVD.comp B.differentiable y).hasFDerivAt).add_const _).fderiv
  have hWH (y v : E) : ρ * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ W) y v v := by
    rw [hWD, hessian_comp_linear hVD hVD₂ B y v, ContinuousLinearMap.comp_apply]
    have h := hH (B y) (B v)
    change ρ * ‖A (A.symm v)‖ ^ 2 ≤ _ at h
    rw [A.apply_symm_apply] at h
    exact h
  let K' : ℝ≥0 := K * ‖B‖₊ ^ 2
  let M' : ℝ≥0 := M * ‖B‖₊
  have hF₁ (y : E) : ‖fderiv ℝ F y‖ ≤ M' := by
    change ‖fderiv ℝ (f ∘ B) y‖ ≤ _
    rw [fderiv_comp_linear hfD B]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _))
  have hF₂ (y : E) : ‖fderiv ℝ (fderiv ℝ F) y‖ ≤ K' := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    change ‖fderiv ℝ (fderiv ℝ (f ∘ B)) y v‖ ≤ _
    rw [hessian_comp_linear hfD hfD₂ B y v]
    calc
      _ ≤ ‖fderiv ℝ (fderiv ℝ f) (B y) (B v)‖ * ‖B‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (‖fderiv ℝ (fderiv ℝ f) (B y)‖ * ‖B v‖) * ‖B‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ ((K : ℝ) * (‖B‖ * ‖v‖)) * ‖B‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul (hK _) (B.le_opNorm v) (norm_nonneg _) K.coe_nonneg)
          (norm_nonneg _)
      _ = (K' : ℝ) * ‖v‖ := by simp [K', pow_two]; ring
  have hmap : (expPotentialMeasure V).map A = expPotentialMeasure W :=
    map_expPotentialMeasure_linearEquiv A hV.continuous
  have hprob : IsProbabilityMeasure (expPotentialMeasure W) := by
    rw [← hmap]
    exact (Measure.isProbabilityMeasure_map_iff A.continuous.measurable.aemeasurable).mpr inferInstance
  have hv := brascampLieb_uniform hρ hW hWH hF hF₂ hF₁
  rw [← hmap] at hv
  let e := A.toHomeomorph.toMeasurableEquiv
  change Var[F; (expPotentialMeasure V).map e] ≤
    (∫ y, ‖fderiv ℝ F y‖ ^ 2 ∂(expPotentialMeasure V).map e) / ρ at hv
  rw [variance_map_equiv, integral_map_equiv] at hv
  have heF : F ∘ e = f := by
    funext x
    change f (A.symm (A x)) = f x
    rw [A.symm_apply_apply]
  rw [heF] at hv
  have heD : (fun x ↦ ‖fderiv ℝ F (e x)‖ ^ 2) =
      fun x ↦ ‖(fderiv ℝ f x).comp B‖ ^ 2 := by
    funext x
    change ‖fderiv ℝ (f ∘ B) (e x)‖ ^ 2 = _
    rw [fderiv_comp_linear hfD B]
    change ‖(fderiv ℝ f (A.symm (A x))).comp B‖ ^ 2 = _
    rw [A.symm_apply_apply]
  rw [heD] at hv
  exact hv

/-- Matrix-metric uniform-curvature Brascamp–Lieb. The Hessian dominates
`ρ * ‖A v‖²` for any invertible linear map `A`; the energy is the dual
quadratic form, here written as the squared operator norm of
`Df ∘ A⁻¹`. This does not replace a positive-definite stiffness matrix by
its smallest eigenvalue. -/
theorem brascampLieb_uniform_metric {V f : E → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (A : E ≃L[ℝ] E) (hV : ContDiff ℝ 2 V)
    (hH : ∀ x v : E, ρ * ‖A v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ V) x v v)
    (hf : ContDiff ℝ 2 f) {K M : ℝ≥0}
    (hK : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ K) (hM : ∀ x, ‖fderiv ℝ f x‖ ≤ M) :
    Var[f; (volume : Measure E).tilted (fun x ↦ -V x)] ≤
      (∫ x, ‖(fderiv ℝ f x).comp A.symm.toContinuousLinearMap‖ ^ 2
        ∂((volume : Measure E).tilted (fun x ↦ -V x))) / ρ := by
  let R := max 1 ‖A.symm.toContinuousLinearMap‖
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hρ' : 0 < ρ / R ^ 2 := div_pos hρ (by positivity)
  have hHV (x v : E) : ρ / R ^ 2 * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ V) x v v := by
    refine le_trans ?_ (hH x v)
    have h := A.symm.toContinuousLinearMap.le_opNorm (A v)
    change ‖A.symm (A v)‖ ≤ _ at h
    rw [A.symm_apply_apply] at h
    have hh : ‖v‖ ≤ R * ‖A v‖ := h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    have hs := pow_le_pow_left₀ (norm_nonneg _) hh 2
    rw [mul_pow] at hs
    rw [show ρ / R ^ 2 * ‖v‖ ^ 2 = (ρ * ‖v‖ ^ 2) / R ^ 2 by ring]
    apply (div_le_iff₀ (show 0 < R ^ 2 by positivity)).mpr
    calc
      _ ≤ ρ * (R ^ 2 * ‖A v‖ ^ 2) := mul_le_mul_of_nonneg_left hs hρ.le
      _ = _ := by ring
  let W (x : E) := V x + Real.log (∫ y, Real.exp (-V y))
  have hW : ContDiff ℝ 2 W := hV.add contDiff_const
  have hWD : fderiv ℝ W = fderiv ℝ V :=
    funext fun x ↦ ((hV.differentiable (by norm_num) x).hasFDerivAt.add_const _).fderiv
  have hWH (x v : E) : ρ * ‖A v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ W) x v v := by rw [hWD]; exact hH x v
  have hi := strongConvex_integrable_density hρ' hV.continuous
    (strongConvexOn_of_hessian_lower hV hHV) (hV.differentiable (by norm_num) 0)
  have he : (volume : Measure E).tilted (fun x ↦ -V x) = expPotentialMeasure W :=
    tilted_eq_expPotentialMeasure_shift hi
  have : IsProbabilityMeasure (expPotentialMeasure W) := by
    rw [← he]
    exact isProbabilityMeasure_tilted hi
  rw [he]
  exact brascampLieb_metric_aux hρ A hW hWH hf hK hM

end TruthMines.Core.Probability.LogConcavity
