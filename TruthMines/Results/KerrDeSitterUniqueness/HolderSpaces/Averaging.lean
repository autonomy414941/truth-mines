/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces.Composition
public import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Averaging bounded Hölder jets under a probability measure

Only measurability of the pointwise derivative jets is required. In particular
we do not require norm continuity of the family in the big Hölder space, which
would incorrectly exclude translation averages of general big Hölder functions.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Filter Set MeasureTheory
open scoped NNReal Topology ContDiff

namespace TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces

open TruthMines.Core.Analysis.HolderSpaces

variable {E F T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [MeasurableSpace T] (μ : Measure T) [IsProbabilityMeasure μ]

/-- Pointwise probability average of a family of functions. -/
def averageFunction (f : T → E → F) (x : E) : F := ∫ t, f t x ∂μ

/-- The average of its genuine derivative jets. -/
def averageJet (f : T → E → F) (n : ℕ) (x : E) : E [×n]→L[ℝ] F :=
  ∫ t, iteratedFDeriv ℝ n (f t) x ∂μ

variable {m : ℕ} {α : ℝ≥0} {C : ℝ} {f : T → E → F}
  (hC : 0 ≤ C) (hf : ∀ t, HolderJetBoundsOn m α C (f t) univ)
  (hmeas : ∀ n ≤ m, ∀ x : E, AEStronglyMeasurable (fun t => iteratedFDeriv ℝ n (f t) x) μ)

omit [CompleteSpace F] in
include hf hmeas in
private theorem averageJet_integrable {n : ℕ} (hn : n ≤ m) (x : E) :
    Integrable (fun t => iteratedFDeriv ℝ n (f t) x) μ := by
  apply (integrable_const (μ := μ) C).mono' (hmeas n hn x)
  exact Eventually.of_forall fun t =>
    (hf t).norm_le n hn x (mem_univ _)

include hf hmeas in
private theorem averageJet_hasFDerivAt {n : ℕ} (hn : n < m) (x : E) :
    HasFDerivAt (averageJet μ f n)
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) F
        (averageJet μ f (n+1) x)) x := by
  let K := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) F
  have hdiff (t : T) (y : E) :
      HasFDerivAt (fun z => iteratedFDeriv ℝ n (f t) z)
        (K (iteratedFDeriv ℝ (n+1) (f t) y)) y := by
    have hsm : ContDiff ℝ m (f t) := contDiff_iff_contDiffAt.2
      fun z => (hf t).smooth z (mem_univ _)
    have h := (hsm.differentiable_iteratedFDeriv (by exact_mod_cast hn) y).hasFDerivAt
    rw [fderiv_iteratedFDeriv, Function.comp_apply] at h
    exact h
  have h := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ)
    (Metric.ball_mem_nhds x zero_lt_one)
    (Eventually.of_forall fun y => hmeas n hn.le y)
    (averageJet_integrable μ hf hmeas hn.le x)
    (K.continuous.comp_aestronglyMeasurable (hmeas (n+1) (by omega) x))
    (bound := fun _ : T => C)
    (Eventually.of_forall fun t y _ => by
      rw [K.norm_map]
      exact (hf t).norm_le (n+1) (by omega) y (mem_univ _))
    (integrable_const C)
    (Eventually.of_forall fun t y _ => hdiff t y)
  let L : (E [×(n+1)]→L[ℝ] F) →L[ℝ] (E →L[ℝ] E [×n]→L[ℝ] F) :=
    K.toContinuousLinearEquiv.toContinuousLinearMap
  have hc := ContinuousLinearMap.integral_comp_comm (𝕜 := ℝ)
    (E := E [×(n+1)]→L[ℝ] F) (Fₗ := E →L[ℝ] E [×n]→L[ℝ] F) L (averageJet_integrable μ hf hmeas (Nat.succ_le_of_lt hn) x)
  change _ = K (averageJet μ f (n+1) x) at hc
  rw [← hc]
  exact h

include hf hmeas in
private theorem averageJet_zero (x : E) :
    averageJet μ f 0 x =
      (continuousMultilinearCurryFin0 ℝ E F).symm (averageFunction μ f x) := by
  let L := (continuousMultilinearCurryFin0 ℝ E F).toContinuousLinearEquiv.toContinuousLinearMap
  apply (continuousMultilinearCurryFin0 ℝ E F).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  change L (∫ t, iteratedFDeriv ℝ 0 (f t) x ∂μ) = _
  rw [← L.integral_comp_comm (averageJet_integrable μ hf hmeas (Nat.zero_le m) x)]
  simp only [averageFunction, iteratedFDeriv_zero_eq_comp, Function.comp_apply, L,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.apply_symm_apply]

include hf hmeas in
/-- Differentiation under the average through the highest indicated order. -/
theorem iteratedFDeriv_averageFunction {n : ℕ} (hn : n ≤ m) :
    iteratedFDeriv ℝ n (averageFunction μ f) = averageJet μ f n := by
  induction n with
  | zero =>
    rw [iteratedFDeriv_zero_eq_comp]
    exact funext fun x => (averageJet_zero μ hf hmeas x).symm
  | succ n ih =>
    rw [iteratedFDeriv_succ_eq_comp_left, ih (by omega)]
    funext x
    rw [Function.comp_apply, (averageJet_hasFDerivAt μ hf hmeas (by omega) x).fderiv,
      LinearIsometryEquiv.symm_apply_apply]

omit [CompleteSpace F] in
include hf hmeas in
private theorem norm_averageJet_sub_le {n : ℕ} (hn : n ≤ m) (x y : E) :
    ‖averageJet μ f n x - averageJet μ f n y‖ ≤ C * dist x y ^ (α:ℝ) := by
  rw [averageJet, averageJet, ← integral_sub
    (averageJet_integrable μ hf hmeas hn x) (averageJet_integrable μ hf hmeas hn y)]
  simpa using norm_integral_le_of_norm_le_const (μ := μ) (Eventually.of_forall fun t =>
    (hf t).norm_sub_le n hn x (mem_univ _) y (mem_univ _))

omit [CompleteSpace F] in
include hC hf hmeas in
private theorem averageJet_holder {n : ℕ} (hn : n ≤ m) :
    HolderWith C.toNNReal α (averageJet μ f n) := by
  apply (holderWith_iff_differenceQuotient_le _ α _).2
  intro z
  have hp : 0 < dist z.val.1 z.val.2 ^ (α:ℝ) :=
    Real.rpow_pos_of_pos (dist_pos.mpr z.property) _
  unfold differenceQuotient
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), mul_comm, ← div_eq_mul_inv]
  apply (div_le_iff₀ hp).2
  simpa only [Real.coe_toNNReal C hC] using norm_averageJet_sub_le μ hf hmeas hn z.val.1 z.val.2

include hC hf hmeas in
/-- Averages preserve a common bound on all actual Hölder jets. -/
theorem averageFunction_bounds (hα : 0 < α) :
    HolderJetBoundsOn m α C (averageFunction μ f) univ := by
  have hcont : ContDiff ℝ m (averageFunction μ f) := by
    apply contDiff_nat_iff_continuous_differentiable.2
    constructor
    · intro n hn
      rw [iteratedFDeriv_averageFunction μ hf hmeas hn]
      exact (averageJet_holder μ hC hf hmeas hn).continuous hα
    · intro n hn
      rw [iteratedFDeriv_averageFunction μ hf hmeas hn.le]
      exact fun x => (averageJet_hasFDerivAt μ hf hmeas hn x).differentiableAt
  refine ⟨fun x _ => hcont.contDiffAt, ?_, ?_⟩
  · intro n hn x _
    rw [iteratedFDeriv_averageFunction μ hf hmeas hn, averageJet]
    simpa using norm_integral_le_of_norm_le_const (μ := μ)
      (Eventually.of_forall fun t => (hf t).norm_le n hn x (mem_univ _))
  · intro n hn x _ y _
    rw [iteratedFDeriv_averageFunction μ hf hmeas hn]
    exact norm_averageJet_sub_le μ hf hmeas hn x y

end TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces
end
