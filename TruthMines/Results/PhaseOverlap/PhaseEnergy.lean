module

public import TruthMines.Results.PhaseOverlap.Statement
public import TruthMines.Results.PhaseOverlap.Bisectors
import TruthMines.Core.Probability.GaussianProjection

/-!
# The angular interaction kernel

The kernel is 1 + c arcsin(c) / √(1 − c²) away from parallel pairs,
and infinite at both c = 1 and c = −1. It is averaged against squared
shortfall, so covered pairs cost zero even at these endpoints.
-/

@[expose] public section

open Set Metric MeasureTheory Real ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.PhaseOverlap

open ReciprocalCapacity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "S" => sphere (0 : E) 1

lemma kernel_top (p : S × S) (hs : sine p = 0) : angularKernel p = ∞ := by
  have hc : corr p ≠ 0 := by
    intro he
    simp [sine, he] at hs
  have hp : 0 < corr p * arcsin (corr p) := by
    rcases lt_or_gt_of_ne hc with h|h
    · exact mul_pos_of_neg_of_neg h (lt_of_not_ge fun hu => h.not_ge (arcsin_nonneg.mp hu))
    exact mul_pos h (arcsin_pos.mpr h)
  rw [angularKernel, hs, ENNReal.ofReal_zero, div_eq_mul_inv, ENNReal.inv_zero,
    ENNReal.mul_top (ENNReal.ofReal_pos.mpr hp).ne', add_top]

lemma kernel_eq (p : S × S) (hs : 0 < sine p) :
    angularKernel p = ENNReal.ofReal (angleFactor (corr p) / sine p) := by
  change _ = ENNReal.ofReal ((sine p + corr p * arcsin (corr p)) / sine p)
  rw [add_div, div_self hs.ne', ENNReal.ofReal_add zero_le_one
    (div_nonneg (asin_product _) hs.le), ENNReal.ofReal_one, ENNReal.ofReal_div_of_pos hs]
  rfl

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma nonzero_pair (p : S × S) :
    ∀ᵐ h ∂stdGaussian E, ⟪(p.1 : E),h⟫ ≠ 0 ∧ ⟪(p.2 : E),h⟫ ≠ 0 := by
  have he (a : S) : (a : E) ≠ 0 := norm_ne_zero_iff.mp
    (by rw [unit_norm]; exact one_ne_zero)
  exact (TruthMines.Core.Probability.GaussianProjection.ae_inner_ne (he p.1)).and (TruthMines.Core.Probability.GaussianProjection.ae_inner_ne (he p.2))

private lemma parallel (p : S × S) (hs : sine p = 0) :
    (∫⁻ h, chartKernel h p ∂stdGaussian E) = ∞ := by
  have he : (fun h => chartKernel h p) =ᵐ[stdGaussian E] fun _ => ∞ := by
    filter_upwards [nonzero_pair p] with h hh
    have hu := distance_product p hh.1 hh.2
    rw [hs, zero_mul] at hu
    have hd := (mul_eq_zero.mp hu).resolve_left (abs_ne_zero.mpr (mul_ne_zero hh.1 hh.2))
    rw [chartKernel, kernel, hd, ENNReal.ofReal_zero, div_eq_mul_inv, ENNReal.inv_zero,
      ENNReal.mul_top height_pos.ne']
  rw [lintegral_congr_ae he, lintegral_const, measure_univ, mul_one]

lemma chart_average (p : S × S) :
    ENNReal.ofReal (2*π) * (∫⁻ h, chartKernel h p ∂stdGaussian E) = angularKernel p := by
  rcases eq_or_lt_of_le (sqrt_nonneg (1 - corr p ^ 2)) with hs|hs
  · rw [parallel p hs.symm, kernel_top p hs.symm,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
  change 0 < sine p at hs
  have hm : Measurable (bisectors p) := by unfold bisectors; fun_prop
  have he : (fun h => chartKernel h p) =ᵐ[stdGaussian E]
      fun h => ENNReal.ofReal ((√(2*π))⁻¹ / (2 * sine p)) *
        ENNReal.ofReal (quad (corr p) (bisectors p h)) :=
    (nonzero_pair p).mono fun _ hh => kernel_quad p hs hh.1 hh.2
  obtain ⟨hl,hu⟩ := abs_le.mp (corr_bound p)
  have hq : Measurable fun z => ENNReal.ofReal (quad (corr p) z) :=
    (quad_measurable _).ennreal_ofReal
  rw [kernel_eq p hs, lintegral_congr_ae he, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_map hq hm, map_bisectors p hs, quad_integral hl hu,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp
  ring

lemma measurable_chartKernel :
    Measurable (fun z : E × (S × S) => chartKernel z.1 z.2) := by
  unfold chartKernel kernel chart
  fun_prop

private lemma transfer {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    {η : Measure Ω} {σ : Measure T} [SFinite η] [SFinite σ] {f : T → ℝ≥0∞}
    {K : Ω → T → ℝ≥0∞} {G : T → ℝ≥0∞} {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hf : Measurable f) (hk : Measurable (fun z : Ω × T => K z.1 z.2))
    (h : ∀ t, c * (∫⁻ a, K a t ∂η) = G t) :
    c * (∫⁻ a, ∫⁻ t, f t * K a t ∂σ ∂η) = ∫⁻ t, f t * G t ∂σ := by
  have hm : Measurable (fun z : Ω × T => f z.2 * K z.1 z.2) := (hf.comp measurable_snd).mul hk
  rw [lintegral_lintegral_swap (f := fun a t => f t * K a t) hm.aemeasurable,
    ← lintegral_const_mul' _ _ hc]
  apply lintegral_congr
  intro t
  have hk' : Measurable fun a => K a t := hk.comp measurable_prodMk_right
  rw [lintegral_const_mul _ hk', mul_left_comm, h]

theorem energy_eq (μ ν : Measure (sphere (0 : E) 1)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (l r : Label (sphere (0 : E) 1)) :
    ENNReal.ofReal (2*π) * averageEnergy μ ν l r = energy μ ν l r angularKernel := by
  exact transfer (η := stdGaussian E) (σ := μ.prod ν) (K := chartKernel) (G := angularKernel)
    (f := fun p => shortfall l r p ^ 2) (c := ENNReal.ofReal (2*π)) ENNReal.ofReal_ne_top
    ((measurable_shortfall l r).pow_const (2 : ℕ)) measurable_chartKernel chart_average

end TruthMines.PhaseOverlap
