module

public import TruthMines.Core.Probability.Martingale.ConditionalLaw
public import TruthMines.Core.Probability.Martingale.CenteredSquares
import all TruthMines.Core.Probability.Martingale.CenteredSquares
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Mean-square deterministic variation and the regular Lévy theorem

Explicit L⁴ integrability of the process gives L² integrability of the
literal squared-increment sum. Mean-square convergence of that sum
implies the mean-absolute convergence required by the conditional law.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal ProbabilityTheory Topology

noncomputable section

namespace TruthMines.Core.Probability.Martingale

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {F : Filtration ℝ mΩ} {M : ℝ → Ω → ℝ} {v : ℝ → ℝ}

/-- Deterministic quadratic variation as the genuine mean-square
partition convergence condition on every subinterval, with square
integrability of the actual differences included in the predicate. -/
def HasMeanSquareDeterministicQV (M : ℝ → Ω → ℝ) (μ : Measure Ω)
    (v : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ s t, s ∈ Icc a b → t ∈ Icc a b → s ≤ t →
    (∀ n, Integrable (fun ω ↦ (uniformQuadraticVariation M s t n ω - (v t-v s))^2) μ) ∧
    Tendsto (fun n : ℕ ↦ ∫ ω, (uniformQuadraticVariation M s t n ω - (v t-v s))^2 ∂μ)
      atTop (𝓝 0)

omit [IsProbabilityMeasure μ] in
private theorem uniformQuadraticVariation_memLp
    (h4 : ∀ t, MemLp (M t) 4 μ) (s t : ℝ) (n : ℕ) :
    MemLp (uniformQuadraticVariation M s t n) 2 μ := by
  unfold uniformQuadraticVariation
  apply memLp_finsetSum
  intro i _
  let D := increment M (uniformGrid s t n i) (uniformGrid s t n (i+1))
  have hD : MemLp D 4 μ := (h4 _).sub (h4 _)
  exact memLp_sq_of_four hD

private theorem meanAbs_le_of_sq {Y : Ω → ℝ} (hY : MemLp Y 2 μ) {ε : ℝ} (hε : 0 < ε) :
    (∫ ω, |Y ω| ∂μ) ≤ ε/2 + (∫ ω, Y ω^2 ∂μ)/ε := by
  have h1 := (hY.integrable (by norm_num)).abs
  have h2 : Integrable (fun ω ↦ Y ω^2) μ := by
    simp only [pow_two]; exact hY.integrable_mul hY
  have hpt (ω : Ω) : |Y ω| ≤ ε/2 + Y ω^2/ε := by
    have h : ε * |Y ω| ≤ ε^2/2 + Y ω^2 := by
      nlinarith [sq_nonneg (|Y ω|-ε/2), sq_abs (Y ω), sq_nonneg ε]
    have hh : |Y ω| ≤ (ε^2/2 + Y ω^2)/ε := by
      apply (le_div_iff₀ hε).mpr
      linarith [h]
    convert hh using 1
    field_simp [hε.ne']
  have h := integral_mono h1 ((integrable_const (ε/2)).add (h2.div_const ε)) hpt
  simp only [Pi.add_apply] at h
  rw [integral_add (integrable_const (ε/2)) (h2.div_const ε)] at h
  simpa [integral_div] using h

/-- The mean-square convergence appearing in regular stochastic
quadratic variation implies the mean-absolute convergence used in the
conditional Gaussian proof. No default-zero integral is used. -/
theorem meanSquareQV_implies_deterministicQV (h4 : ∀ t, MemLp (M t) 4 μ)
    {a b : ℝ} (hQV : HasMeanSquareDeterministicQV M μ v a b) :
    HasDeterministicQuadraticVariation M μ v a b := by
  intro s t hs ht hst
  let Y (n : ℕ) (ω : Ω) := uniformQuadraticVariation M s t n ω - (v t-v s)
  have hY (n : ℕ) : MemLp (Y n) 2 μ :=
    (uniformQuadraticVariation_memLp h4 s t n).sub (memLp_const _)
  have hlim : Tendsto (fun n : ℕ ↦ ∫ ω, (Y n ω)^2 ∂μ) atTop (𝓝 0) :=
    (hQV s t hs ht hst).2
  refine ⟨fun n ↦ ((hY n).integrable (by norm_num)).abs, ?_⟩
  change Tendsto (fun n : ℕ ↦ ∫ ω, |Y n ω| ∂μ) atTop (𝓝 0)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε2 : 0 < ε^2/2 := by positivity
  filter_upwards [hlim.eventually (eventually_lt_nhds hε2)] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun ω ↦ abs_nonneg (Y n ω))]
  refine (meanAbs_le_of_sq (hY n) hε).trans_lt ?_
  have : (∫ ω, Y n ω ^ 2 ∂μ)/ε < ε/2 :=
    (div_lt_iff₀ hε).mpr (by linarith only [hn, show ε/2*ε=ε^2/2 by ring])
  linarith

/-- The total fourth-order mesh error tends to zero directly from
mean-square deterministic quadratic variation and clock continuity,
using the centered-square martingale-difference identity. -/
theorem fourth_variation_tendsto_zero (hM : Martingale M F μ)
    (h4 : ∀ t, MemLp (M t) 4 μ)
    {a b : ℝ} (hcont : ContinuousOn v (Icc a b))
    (hQV : HasMeanSquareDeterministicQV M μ v a b)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range (n+1), ∫ ω,
      (increment M (uniformGrid s t n i) (uniformGrid s t n (i+1)) ω)^4 ∂μ) atTop (𝓝 0) := by
  have h := meanSquareQV_implies_deterministicQV h4 hQV
  have hmono : MonotoneOn v (Icc a b) :=
    fun x hx y hy hxy ↦ sub_nonneg.mp (clock_increment_nonneg hM h4 h hx hy hxy)
  have hlim := (hQV s t hs ht hst).2.add (clock_square_sum_tendsto hcont hmono hs ht hst)
  simp only [add_zero] at hlim
  exact hlim.congr (fun n ↦ (fourth_sum_eq_variation_error_add_clock hM h4 h hs ht hst n).symm)

/-- Regular deterministic-clock Lévy characterization: a real martingale
with L⁴ coordinates, a continuous deterministic clock and actual
mean-square deterministic quadratic variation has exactly Gaussian
increments independent of the full past. No separate fourth-increment
rate or Lipschitz clock condition is assumed or needed. The conclusion
concerns fixed-time laws, not pathwise continuity of the original
process. -/
theorem levy_deterministic_clock (hM : Martingale M F μ)
    (h4 : ∀ t, MemLp (M t) 4 μ)
    {a b : ℝ} (hcont : ContinuousOn v (Icc a b))
    (hQV : HasMeanSquareDeterministicQV M μ v a b)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    (∀ A, MeasurableSet[F s] A →
      Measure.map (increment M s t) (μ.restrict A) =
        μ A • gaussianReal 0 ((v t-v s).toNNReal)) ∧
    Indep (F s) (MeasurableSpace.comap (increment M s t) (borel ℝ)) μ := by
  have h := meanSquareQV_implies_deterministicQV h4 hQV
  have h4lim := fourth_variation_tendsto_zero hM h4 hcont hQV hs ht hst
  exact ⟨fun A hA ↦ conditional_gaussian_increment_law hM h4 hcont h hs ht hst h4lim hA,
    gaussian_increment_indep_past hM h4 hcont h hs ht hst h4lim⟩

end TruthMines.Core.Probability.Martingale
