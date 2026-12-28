module

public import TruthMines.Results.LatticeSpectralCondition.Wilson.Directions

/-!
# The connected Wilson pairing
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.LatticeSpectralCondition.Wilson

open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.YangMills4DPlaquetteCorrelationLength
open TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
open MeasureTheory Filter
open scoped Topology

variable {N : ℕ} {β : ℝ} {μ : ProbabilityMeasure (InfiniteGaugeConfig N)}

def mean (μ : ProbabilityMeasure (InfiniteGaugeConfig N)) (x : Local N) : ℂ :=
  ∫ u, x.function u ∂(μ : Measure _)

def center (μ : ProbabilityMeasure (InfiniteGaugeConfig N)) (x : Local N) :
    C(InfiniteGaugeConfig N, ℂ) :=
  x.function - ContinuousMap.const _ (mean μ x)

theorem center_apply (x : Local N) (u : InfiniteGaugeConfig N) :
    center μ x u = x.function u - mean μ x := rfl

theorem center_zero (x : Local N) :
    (∫ u, center μ x u ∂(μ : Measure _)) = 0 := by
  simp_rw [center_apply]
  rw [integral_sub (x.function.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) (integrable_const _)]
  simp [mean]

theorem center_depends {S : Set LinkZ4} {x : Local N} (h : DependsOn x.function S) :
    DependsOn (center μ x) S := by
  intro u v huv
  rw [center_apply, center_apply, h huv]

theorem center_gauge (x : Local N) : GaugeInvariant (center μ x) := by
  intro g u
  rw [center_apply, center_apply, x.gauge g u]

variable (hμ : IsEvenTimePeriodicLimit N β μ)

include hμ in
theorem stationary_integral (d : SiteZ4) {f : InfiniteGaugeConfig N → ℂ} (hf : Continuous f) :
    (∫ u, f (latticeTranslate d u) ∂(μ : Measure _)) = ∫ u, f u ∂(μ : Measure _) := by
  have h := limit_preserves_latticeTranslate hμ d
  exact (integral_map h.measurable.aemeasurable hf.aestronglyMeasurable).symm.trans
    (by rw [h.map_eq])

include hμ in
theorem center_shift (d : SiteZ4) (x : Local N) (u : InfiniteGaugeConfig N) :
    center μ (x.shift d) u = center μ x (latticeTranslate d u) := by
  have he : mean μ (x.shift d) = mean μ x := stationary_integral hμ d x.function.continuous
  rw [center_apply, Local.shift_apply, he, center_apply]

/-- Use the connected pairing. Centering just the second insertion suffices,
and avoids requiring an extra invariance axiom for recentering the first. -/
def connectedField : Field (Local N) where
  shift d := Local.shift (displacement d)
  pair x y := ∫ u, star (x.function u) * center μ y u ∂(μ : Measure _)
  shift_shift a b x := by
    apply Local.ext
    intro u
    simp only [Local.shift_apply, latticeTranslate_add, displacement_add]
    rw [add_comm]
  stationary a b x y := by
    let f (u : InfiniteGaugeConfig N) :=
      star (x.function u) * center μ y (latticeTranslate (displacement (b-a)) u)
    have hf : Continuous f := x.function.continuous.star.mul
      ((center μ y).continuous.comp (continuous_latticeTranslate _))
    simp_rw [Local.shift_apply, center_shift hμ]
    refine Eq.trans ?_ (stationary_integral hμ (displacement a) hf)
    simp only [latticeTranslate_add, ← displacement_add, sub_add_cancel]
  bounded x y := by
    refine ⟨‖x.function‖ * ‖center μ y‖, fun d => ?_⟩
    simp_rw [center_shift hμ]
    have he (u : InfiniteGaugeConfig N) :
        ‖star (x.function u) * center μ y (latticeTranslate (displacement d) u)‖ ≤
          ‖x.function‖ * ‖center μ y‖ := by
      rw [norm_mul, norm_star]
      exact mul_le_mul (x.function.norm_coe_le_norm u) ((center μ y).norm_coe_le_norm _)
        (norm_nonneg _) (norm_nonneg _)
    simpa using norm_integral_le_of_norm_le_const (μ := (μ : Measure _))
      (Eventually.of_forall he)

theorem connectedField_pair {θ : InfiniteGaugeConfig N → InfiniteGaugeConfig N}
    (hc : Continuous θ) (d : Offset) (x y z : Local N)
    (hz : ∀ u, z.function u = x.function (θ u)) :
    (connectedField hμ).pair z ((connectedField hμ).shift d y) =
      ∫ u, star (center μ x (θ u)) * center μ y (latticeTranslate (displacement d) u)
        ∂(μ : Measure _) := by
  let f (u : InfiniteGaugeConfig N) := center μ y (latticeTranslate (displacement d) u)
  have hf : Continuous f := (center μ y).continuous.comp (continuous_latticeTranslate _)
  have hf0 : (∫ u, f u ∂(μ : Measure _)) = 0 :=
    (stationary_integral hμ _ (center μ y).continuous).trans (center_zero _)
  change (∫ u, star (z.function u) * center μ (y.shift (displacement d)) u ∂(μ : Measure _)) =
    ∫ u, star (center μ x (θ u)) * f u ∂(μ : Measure _)
  simp_rw [center_shift hμ, hz]
  have he (u : InfiniteGaugeConfig N) :
      star (center μ x (θ u)) * f u = star (x.function (θ u)) * f u - star (mean μ x) * f u := by
    rw [center_apply, star_sub, sub_mul]
  simp_rw [he]
  have h1 : Integrable (fun u => star (x.function (θ u)) * f u) (μ : Measure _) :=
    ((x.function.continuous.comp hc).star.mul hf).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h2 : Integrable (fun u => star (mean μ x) * f u) (μ : Measure _) :=
    (continuous_const.mul hf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_sub h1 h2, integral_const_mul, hf0, mul_zero, sub_zero]

end TruthMines.LatticeSpectralCondition.Wilson
