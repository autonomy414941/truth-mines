/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Analysis.EllipticRegularity.Schauder.ResolventEquation

/-! # Commutation of the heat resolvent with derivatives and linear maps

Moving the spatial derivative onto the translated input, rather than
differentiating the kernel near time zero, proves commutation for bounded
continuously differentiable functions with bounded derivative. The proof
uses the actual Bochner integrals and supplies the higher-order Schauder
estimates and the left-inverse equation.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Filter MeasureTheory Set
open scoped Topology NNReal

namespace TruthMines.Core.Analysis.EllipticRegularity.Schauder

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

omit [CompleteSpace F] in
theorem heatConvolve_translate (t : ℝ) (f : E → F) (x : E) :
    heatConvolve t f x = ∫ y : E, heatKernel t y • f (x-y) := by
  let g : E → F := fun y => heatKernel t (x-y) • f y
  change (∫ y, g y) = _
  rw [← integral_sub_left_eq_self g volume x]
  congr 1
  funext y
  simp [g]

omit [CompleteSpace F] in
theorem heatConvolve_hasFDerivAt_input {t : ℝ} (ht : 0 < t)
    {f : E → F} (hf : ContDiff ℝ 1 f) {M N : ℝ} (_hM : 0 ≤ M) (_hN : 0 ≤ N)
    (hb : ∀ y, ‖f y‖ ≤ M) (hD : ∀ y, ‖fderiv ℝ f y‖ ≤ N) (x : E) :
    HasFDerivAt (heatConvolve t f) (heatConvolve t (fderiv ℝ f) x) x := by
  have hdf := hf.continuous_fderiv (by simp)
  have hdiff := hf.differentiable (by simp)
  have hf' (z : E) : Continuous (fun y => heatKernel t y • f (z-y)) :=
    (heatKernel_contDiff (E := E) t).continuous.smul (hf.continuous.comp (continuous_const.sub continuous_id))
  have hd' (z : E) : Continuous (fun y => heatKernel t y • fderiv ℝ f (z-y)) :=
    (heatKernel_contDiff (E := E) t).continuous.smul (hdf.comp (continuous_const.sub continuous_id))
  have hi : Integrable (fun y : E => heatKernel t y • f (x-y)) := by
    apply ((heatKernel_integrable (E := E) ht).mul_const M).mono' (hf' x).aestronglyMeasurable
    filter_upwards [] with y
    rw [norm_smul, Real.norm_of_nonneg (heatKernel_pos ht y).le]
    exact mul_le_mul_of_nonneg_left (hb _) (heatKernel_pos ht y).le
  have h := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ)
    (s := univ) (x₀ := x) univ_mem
    (Eventually.of_forall fun z => (hf' z).aestronglyMeasurable) hi
    (hd' x).aestronglyMeasurable
    (F' := fun z y => heatKernel t y • fderiv ℝ f (z-y))
    (bound := fun y => heatKernel t y * N)
    (Eventually.of_forall fun y z hz => by
      rw [norm_smul, Real.norm_of_nonneg (heatKernel_pos ht y).le]
      exact mul_le_mul_of_nonneg_left (hD _) (heatKernel_pos ht y).le)
    ((heatKernel_integrable ht).mul_const N)
    (Eventually.of_forall fun y z hz => by
      have h₁ := (hdiff (z-y)).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const y)
      have hh := h₁.const_smul (heatKernel t y)
      change HasFDerivAt (fun x => heatKernel t y • f (x-y))
        (heatKernel t y • (fderiv ℝ f (z-y)).comp (ContinuousLinearMap.id ℝ E)) z at hh
      rw [ContinuousLinearMap.comp_id] at hh
      exact hh)
  have he : heatConvolve t f = fun z => ∫ y : E, heatKernel t y • f (z-y) :=
    funext (heatConvolve_translate t f)
  rw [he, heatConvolve_translate t (fderiv ℝ f) x]
  exact h

theorem heatResolvent_hasFDerivAt_input {lam : ℝ} (hlam : 0 < lam)
    {f : E → F} (hf : ContDiff ℝ 1 f) {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hb : ∀ y, ‖f y‖ ≤ M) (hD : ∀ y, ‖fderiv ℝ f y‖ ≤ N) (x : E) :
    HasFDerivAt (heatResolvent lam f) (heatResolvent lam (fderiv ℝ f) x) x := by
  have hdf := hf.continuous_fderiv (by simp)
  let μ := volume.restrict (Ioi (0:ℝ))
  have hm (z : E) : AEStronglyMeasurable
      (fun t : ℝ => Real.exp (-lam*t) • heatConvolve t f z) μ :=
    (heatResolvent_integrable hlam hf.continuous hM hb z).1
  have hmd : AEStronglyMeasurable
      (fun t : ℝ => Real.exp (-lam*t) • heatConvolve t (fderiv ℝ f) x) μ :=
    (heatResolvent_integrable hlam hdf hN hD x).1
  have h := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (𝕜 := ℝ) (μ := μ) (s := univ) univ_mem
    (Eventually.of_forall hm)
    (heatResolvent_integrable hlam hf.continuous hM hb x)
    hmd
    (F' := fun z t => Real.exp (-lam*t) • heatConvolve t (fderiv ℝ f) z)
    (bound := fun t => Real.exp (-lam*t)*N)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      intro z hz
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (norm_heatConvolve_le ht hN hD z) (Real.exp_pos _).le)
    (by simpa only [Real.rpow_zero, mul_one] using
      (timeMoment_integrable hlam (q := 0) (by norm_num)).mul_const N)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      intro z hz
      exact (heatConvolve_hasFDerivAt_input ht hf hM hN hb hD z).const_smul (Real.exp (-lam*t)))
  exact h

theorem fderiv_heatResolvent_input {lam : ℝ} (hlam : 0 < lam)
    {f : E → F} (hf : ContDiff ℝ 1 f) {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hb : ∀ y, ‖f y‖ ≤ M) (hD : ∀ y, ‖fderiv ℝ f y‖ ≤ N) :
    fderiv ℝ (heatResolvent lam f) = heatResolvent lam (fderiv ℝ f) :=
  funext fun x => (heatResolvent_hasFDerivAt_input hlam hf hM hN hb hD x).fderiv

theorem heatConvolve_postcomp {t : ℝ} (ht : 0 < t) (L : F →L[ℝ] G)
    {f : E → F} (hf : Continuous f) {M : ℝ} (hM : 0 ≤ M) (hb : ∀ y, ‖f y‖ ≤ M) (x : E) :
    heatConvolve t (L ∘ f) x = L (heatConvolve t f x) := by
  rw [heatConvolve, heatConvolve, ← L.integral_comp_comm
    (heatConvolve_integrand_integrable ht hf hM hb x)]
  congr 1
  funext y
  rw [map_smul]
  rfl

theorem heatResolvent_postcomp {lam : ℝ} (hlam : 0 < lam) (L : F →L[ℝ] G)
    {f : E → F} (hf : Continuous f) {M : ℝ} (hM : 0 ≤ M) (hb : ∀ y, ‖f y‖ ≤ M) (x : E) :
    heatResolvent lam (L ∘ f) x = L (heatResolvent lam f x) := by
  rw [heatResolvent, heatResolvent, ← L.integral_comp_comm
    (heatResolvent_integrable hlam hf hM hb x)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  change Real.exp (-lam*t) • heatConvolve t (L ∘ f) x = L (Real.exp (-lam*t) • heatConvolve t f x)
  rw [map_smul, heatConvolve_postcomp ht L hf hM hb]

omit [CompleteSpace F] in
theorem heatConvolve_add {t : ℝ} (ht : 0 < t) {f g : E → F}
    (hf : Continuous f) (hg : Continuous g) {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hb : ∀ y, ‖f y‖ ≤ M) (hc : ∀ y, ‖g y‖ ≤ N) (x : E) :
    heatConvolve t (f+g) x = heatConvolve t f x + heatConvolve t g x := by
  unfold heatConvolve
  simp only [Pi.add_apply, smul_add]
  exact integral_add (heatConvolve_integrand_integrable ht hf hM hb x)
    (heatConvolve_integrand_integrable ht hg hN hc x)

theorem heatResolvent_add {lam : ℝ} (hlam : 0 < lam) {f g : E → F}
    (hf : Continuous f) (hg : Continuous g) {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hb : ∀ y, ‖f y‖ ≤ M) (hc : ∀ y, ‖g y‖ ≤ N) (x : E) :
    heatResolvent lam (f+g) x = heatResolvent lam f x + heatResolvent lam g x := by
  unfold heatResolvent
  rw [← integral_add (heatResolvent_integrable hlam hf hM hb x)
    (heatResolvent_integrable hlam hg hN hc x)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  change Real.exp (-lam*t) • heatConvolve t (f+g) x = Real.exp (-lam*t) • heatConvolve t f x + Real.exp (-lam*t) • heatConvolve t g x
  rw [heatConvolve_add ht hf hg hM hN hb hc, smul_add]

omit [CompleteSpace F] in
theorem heatResolvent_smul (lam c : ℝ) (f : E → F) (x : E) :
    heatResolvent lam (c • f) x = c • heatResolvent lam f x := by
  have he (t : ℝ) : heatConvolve t (c • f) x = c • heatConvolve t f x := by
    unfold heatConvolve
    rw [← integral_smul]
    congr 1
    funext y
    exact smul_comm _ _ _
  unfold heatResolvent
  rw [← integral_smul]
  congr 1
  funext t
  rw [he, smul_comm]

end TruthMines.Core.Analysis.EllipticRegularity.Schauder
end
