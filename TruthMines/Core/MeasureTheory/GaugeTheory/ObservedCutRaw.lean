module

public import TruthMines.Core.MeasureTheory.GaugeTheory.ObservedShear
import Mathlib.Tactic

/-!
# Removing the need to observe fitted rows

The original squared row loss can be measured before computing
a trial response. The multiplier relating it to the fitted residual
is the squared norm of the response relative to the trial price.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.Observed

open _root_.MeasureTheory SlabPowers DriftKernel

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ]

omit [T2Space X] [CompactSpace X] [SecondCountableTopology X] [BorelSpace X] [IsProbabilityMeasure μ] in
theorem row_square (A : Form X) :
    hs μ μ A = ∫ x, dot μ (sectionAt A x) (sectionAt A x) ∂μ := by
  simp only [hs,dot,sq,sectionAt,ContinuousMap.coe_mk]

theorem row_integrable (A : Form X) (d : ℝ) :
    Integrable (fun x => d * dot μ (sectionAt A x) (sectionAt A x)) μ := by
  apply finite
  change Continuous fun x => d * ∫ y, A (x,y) * A (x,y) ∂μ
  exact continuous_const.mul (continuousInt μ (by unfold Function.uncurry; fun_prop))

namespace Cut

variable {μ} {K : Form X} (c : Cut μ K)

omit [T2Space X] [CompactSpace X] [SecondCountableTopology X] [BorelSpace X] [IsProbabilityMeasure μ] in
theorem residual_row (u : C(X, ℝ)) (x : X) :
    sectionAt (K - rank u u - revForm (c.remove u).right) x =
    sectionAt (K - revForm c.right) x - (u x - c.Q u x) • u := by
  change sectionAt (K - rank u u - revForm (c.right - rank u (c.Q u))) x = _
  simp only [rev_sub_rank, section_sub, section_rank, sub_smul]
  abel

variable {g : C(X, ℝ)}

theorem oblique (hg : dot μ g g = 1) (ha : 0 < energy μ K g) :
    energy μ K g * c.residualSquare g ≤
      dot μ (fit μ K g) (fit μ K g) * c.square := by
  let u := fit μ K g
  let y := Real.sqrt (energy μ K g)
  have h := Real.sqrt_pos.mpr ha
  have hp : 0 < y := h
  have he : dot μ u g = y := fit_scale μ ha
  change energy μ K g * hs μ μ (K-rank u u - revForm (c.remove u).right) ≤
    dot μ u u * hs μ μ (K - revForm c.right)
  rw [row_square, row_square, ← integral_const_mul, ← integral_const_mul]
  refine integral_mono_ae (row_integrable μ _ _) (row_integrable μ _ _) ?_
  filter_upwards [c.left_action g] with x hx
  have hx' : dot μ (sectionAt (K-revForm c.right) x) g = (u x - c.Q u x) * dot μ u g := by
    rw [he, section_sub, dot_sub]
    change act μ K g x - act μ (revForm c.right) g x =
      ((y⁻¹ • act μ K g : C(X, ℝ)) x - c.Q (y⁻¹ • act μ K g) x) * y
    rw [hx, map_smul]
    simp only [ContinuousMap.smul_apply, smul_eq_mul]
    field_simp
  have hh := gram_row μ _ _ _ _ hg hx'
  rw [he,show y^2 = energy μ K g from Real.sq_sqrt ha.le] at hh
  rw [c.residual_row]
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans hh

end Cut


end TruthMines.Core.MeasureTheory.GaugeTheory.Observed
