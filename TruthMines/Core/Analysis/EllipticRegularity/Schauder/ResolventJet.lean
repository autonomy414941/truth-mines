/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Analysis.EllipticRegularity.Schauder.HeatEstimates
public import TruthMines.Core.Analysis.EllipticRegularity.Schauder.HeatTime
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # The Euclidean heat resolvent and its first two derivatives

The actual heat-kernel Laplace transform is integrable for bounded
continuous input. For positive Hölder exponent, the uniform derivative
bounds are integrable through order two. Differentiation under the
integral obtains the true first and second Fréchet derivatives, without
any density assertion in the big Hölder norm.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set Filter
open scoped NNReal Topology

namespace TruthMines.Core.Analysis.EllipticRegularity.Schauder

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

def timeMoment (lam q : ℝ) : ℝ :=
  ∫ t : ℝ in Ioi 0, Real.exp (-lam*t)*t^q

theorem timeMoment_nonneg (lam q : ℝ) : 0 ≤ timeMoment lam q :=
  setIntegral_nonneg measurableSet_Ioi fun t ht =>
    mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg (le_of_lt (show 0 < t from ht)) _)

theorem timeMoment_integrable {lam q : ℝ} (hlam : 0 < lam) (hq : -1 < q) :
    IntegrableOn (fun t : ℝ => Real.exp (-lam*t)*t^q) (Ioi 0) := by
  simpa only [Real.rpow_one, mul_comm] using
    integrableOn_rpow_mul_exp_neg_mul_rpow (s := q) (p := 1) hq one_pos hlam

theorem timeMoment_zero {lam : ℝ} (hlam : 0 < lam) : timeMoment lam 0 = lam⁻¹ := by
  simp only [timeMoment, Real.rpow_zero, mul_one]
  rw [integral_exp_mul_Ioi (a := -lam) (by linarith) 0]
  simp

/-- Pointwise Laplace transform of the actual heat convolution. -/
def heatResolvent (lam : ℝ) (f : E → F) (x : E) : F :=
  ∫ t : ℝ in Ioi 0, Real.exp (-lam*t) • heatConvolve t f x

/-- The time integral of the n-th spatial derivative convolution. -/
def resolventJet (lam : ℝ) (n : ℕ) (f : E → F) (x : E) : E [×n]→L[ℝ] F :=
  ∫ t : ℝ in Ioi 0, Real.exp (-lam*t) • heatJet t n f x

private theorem norm_heatJet_zero_le {t : ℝ} (ht : 0 < t) {f : E → F}
    (hf : Continuous f) {M : ℝ} (hM : 0 ≤ M) (hb : ∀ y, ‖f y‖ ≤ M) (x : E) :
    ‖heatJet t 0 f x‖ ≤ M := by
  rw [← (continuousMultilinearCurryFin0 ℝ E F).norm_map,
    heatConvolve_eq_jet_zero ht hf hM hb x]
  exact norm_heatConvolve_le ht hM hb x

theorem resolventJet_integrable {lam : ℝ} (hlam : 0 < lam) {f : E → F}
    (hf : Continuous f) {M : ℝ} (hM : 0 ≤ M) (hb : ∀ y, ‖f y‖ ≤ M)
    {H α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hH : HolderWith H α f)
    (n : ℕ) (hn : n ≤ 2) (x : E) :
    IntegrableOn (fun t : ℝ => Real.exp (-lam*t) • heatJet t n f x) (Ioi 0) := by
  have hm : AEStronglyMeasurable (fun t : ℝ => Real.exp (-lam*t) • heatJet t n f x)
      (volume.restrict (Ioi 0)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul
      (heatJet_continuousOn_time n hf hM hb x) |>.aestronglyMeasurable measurableSet_Ioi
  cases n with
  | zero =>
    apply ((timeMoment_integrable hlam (q := 0) (by norm_num)).mul_const M).mono' hm
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.rpow_zero, mul_one]
    exact mul_le_mul_of_nonneg_left (norm_heatJet_zero_le ht hf hM hb x) (Real.exp_pos _).le
  | succ n =>
    have hq : -1 < ((α:ℝ)-(n+1:ℕ))/2 := by
      have ha : 0 < (α:ℝ) := α.coe_pos.mpr hα₀
      have hn' : (n:ℝ) ≤ 1 := by exact_mod_cast (show n ≤ 1 by omega)
      push_cast
      linarith
    apply ((timeMoment_integrable hlam hq).const_mul ((H:ℝ)*heatMoment E (n+1) α)).mono' hm
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc
      _ ≤ Real.exp (-lam*t) * ((H:ℝ)*heatMoment E (n+1) α*t^(((α:ℝ)-(n+1:ℕ))/2)) :=
        mul_le_mul_of_nonneg_left (norm_heatJet_succ_le ht n hf hM hb hα₁ hH x)
          (Real.exp_pos _).le
      _ = _ := by ring

theorem norm_resolventJet_zero_le {lam : ℝ} (hlam : 0 < lam) {f : E → F}
    (hf : Continuous f) {M : ℝ} (hM : 0 ≤ M) (hb : ∀ y, ‖f y‖ ≤ M) (x : E) :
    ‖resolventJet lam 0 f x‖ ≤ M / lam := by
  calc
    _ ≤ ∫ t : ℝ in Ioi 0, Real.exp (-lam*t)*t^(0:ℝ)*M := by
      apply norm_integral_le_of_norm_le ((timeMoment_integrable hlam (q := 0) (by norm_num)).mul_const M)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.rpow_zero, mul_one]
      exact mul_le_mul_of_nonneg_left (norm_heatJet_zero_le ht hf hM hb x) (Real.exp_pos _).le
    _ = _ := by rw [integral_mul_const, ← timeMoment, timeMoment_zero hlam]; ring

theorem norm_resolventJet_succ_le {lam : ℝ} (hlam : 0 < lam) {f : E → F}
    (hf : Continuous f) {M : ℝ} (hM : 0 ≤ M) (hb : ∀ y, ‖f y‖ ≤ M)
    {H α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hH : HolderWith H α f)
    (n : ℕ) (hn : n ≤ 1) (x : E) :
    ‖resolventJet lam (n+1) f x‖ ≤
      (H:ℝ)*heatMoment E (n+1) α*timeMoment lam (((α:ℝ)-(n+1:ℕ))/2) := by
  have hq : -1 < ((α:ℝ)-(n+1:ℕ))/2 := by
    have ha : 0 < (α:ℝ) := α.coe_pos.mpr hα₀
    have hn' : (n:ℝ) ≤ 1 := by exact_mod_cast hn
    push_cast
    linarith
  calc
    _ ≤ ∫ t : ℝ in Ioi 0, ((H:ℝ)*heatMoment E (n+1) α)*
        (Real.exp (-lam*t)*t^(((α:ℝ)-(n+1:ℕ))/2)) := by
      apply norm_integral_le_of_norm_le ((timeMoment_integrable hlam hq).const_mul _)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      calc
        _ ≤ Real.exp (-lam*t)*((H:ℝ)*heatMoment E (n+1) α*t^(((α:ℝ)-(n+1:ℕ))/2)) :=
          mul_le_mul_of_nonneg_left (norm_heatJet_succ_le ht n hf hM hb hα₁ hH x)
            (Real.exp_pos _).le
        _ = _ := by ring
    _ = _ := by rw [integral_const_mul, ← timeMoment]

theorem heatResolvent_eq_jet_zero {lam : ℝ} (hlam : 0 < lam) {f : E → F}
    (hf : Continuous f) {M : ℝ} (hM : 0 ≤ M) (hb : ∀ y, ‖f y‖ ≤ M)
    {H α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hH : HolderWith H α f)
    (x : E) :
    continuousMultilinearCurryFin0 ℝ E F (resolventJet lam 0 f x) = heatResolvent lam f x := by
  let C := (continuousMultilinearCurryFin0 ℝ E F).toContinuousLinearEquiv.toContinuousLinearMap
  change C (∫ t : ℝ in Ioi 0, Real.exp (-lam*t) • heatJet t 0 f x) = _
  rw [← C.integral_comp_comm (resolventJet_integrable hlam hf hM hb hα₀ hα₁ hH 0 (by decide) x)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  change C (Real.exp (-lam*t) • heatJet t 0 f x) = Real.exp (-lam*t) • heatConvolve t f x
  rw [map_smul]
  exact congrArg (Real.exp (-lam*t) • ·) (heatConvolve_eq_jet_zero ht hf hM hb x)

theorem resolventJet_hasFDerivAt {lam : ℝ} (hlam : 0 < lam) {f : E → F}
    (hf : Continuous f) {M : ℝ} (hM : 0 ≤ M) (hb : ∀ y, ‖f y‖ ≤ M)
    {H α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hH : HolderWith H α f)
    (n : ℕ) (hn : n ≤ 1) (x : E) :
    HasFDerivAt (resolventJet lam n f)
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) F
        (resolventJet lam (n+1) f x)) x := by
  let C := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) F
  let μ := volume.restrict (Ioi (0:ℝ))
  let B : ℝ → ℝ := fun t => ((H:ℝ)*heatMoment E (n+1) α)*
        (Real.exp (-lam*t)*t^(((α:ℝ)-(n+1:ℕ))/2))
  have hq : -1 < ((α:ℝ)-(n+1:ℕ))/2 := by
    have ha : 0 < (α:ℝ) := α.coe_pos.mpr hα₀
    have hn' : (n:ℝ) ≤ 1 := by exact_mod_cast hn
    push_cast
    linarith
  have hB : Integrable B μ := (timeMoment_integrable hlam hq).const_mul _
  have hm (k : ℕ) (z : E) : AEStronglyMeasurable
      (fun t : ℝ => Real.exp (-lam*t) • heatJet t k f z) μ :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul
      (heatJet_continuousOn_time k hf hM hb z)).aestronglyMeasurable measurableSet_Ioi
  have h := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ)
    (s := univ) univ_mem
    (Eventually.of_forall (hm n))
    (resolventJet_integrable hlam hf hM hb hα₀ hα₁ hH n (by omega) x)
    ((C.continuous.comp_continuousOn ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul
      (heatJet_continuousOn_time (n+1) hf hM hb x))).aestronglyMeasurable measurableSet_Ioi)
    (F' := fun z t => C (Real.exp (-lam*t) • heatJet t (n+1) f z))
    (bound := B)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      intro z hz
      rw [C.norm_map, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      calc
        _ ≤ Real.exp (-lam*t)*((H:ℝ)*heatMoment E (n+1) α*t^(((α:ℝ)-(n+1:ℕ))/2)) :=
          mul_le_mul_of_nonneg_left (norm_heatJet_succ_le ht n hf hM hb hα₁ hH z)
            (Real.exp_pos _).le
        _ = _ := by dsimp [B]; ring)
    hB
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      intro z hz
      rw [C.map_smul]
      exact (heatJet_hasFDerivAt ht n hf hM hb z).const_smul (Real.exp (-lam*t)))
  let L : (E [×(n+1)]→L[ℝ] F) →L[ℝ] (E →L[ℝ] E [×n]→L[ℝ] F) :=
    C.toContinuousLinearEquiv.toContinuousLinearMap
  have hc := ContinuousLinearMap.integral_comp_comm (𝕜 := ℝ)
    (E := E [×(n+1)]→L[ℝ] F) (Fₗ := E →L[ℝ] E [×n]→L[ℝ] F) L
    (resolventJet_integrable hlam hf hM hb hα₀ hα₁ hH (n+1) (by omega) x)
  change _ = C (resolventJet lam (n+1) f x) at hc
  rw [← hc]
  exact h

/-- Actual derivatives of the spatial resolvent through order two. -/
theorem iteratedFDeriv_heatResolvent {lam : ℝ} (hlam : 0 < lam) {f : E → F}
    (hf : Continuous f) {M : ℝ} (hM : 0 ≤ M) (hb : ∀ y, ‖f y‖ ≤ M)
    {H α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hH : HolderWith H α f)
    (n : ℕ) (hn : n ≤ 2) :
    iteratedFDeriv ℝ n (heatResolvent lam f) = resolventJet lam n f := by
  induction n with
  | zero =>
    rw [iteratedFDeriv_zero_eq_comp]
    funext x
    exact (continuousMultilinearCurryFin0 ℝ E F).symm_apply_eq.mpr
      (heatResolvent_eq_jet_zero hlam hf hM hb hα₀ hα₁ hH x).symm
  | succ n ih =>
    rw [iteratedFDeriv_succ_eq_comp_left, ih (by omega)]
    funext x
    rw [Function.comp_apply, (resolventJet_hasFDerivAt hlam hf hM hb hα₀ hα₁ hH n
      (by omega) x).fderiv, LinearIsometryEquiv.symm_apply_apply]

end TruthMines.Core.Analysis.EllipticRegularity.Schauder
end
