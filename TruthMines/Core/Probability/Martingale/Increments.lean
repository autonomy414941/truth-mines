module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Martingale increments and uniform grids

Basic deterministic time-grid identities and native conditional
martingale orthogonality for the finite-partition Lévy proof.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal NNReal ProbabilityTheory Topology

noncomputable section

namespace TruthMines.Core.Probability.Martingale

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The actual time increment of a real process. -/
def increment (M : ℝ → Ω → ℝ) (s t : ℝ) : Ω → ℝ :=
  fun ω ↦ M t ω - M s ω

/-- Uniform partition of the interval, with n+1 nonzero mesh intervals
when s<t. Defined also outside the partition for convenient induction. -/
def uniformGrid (s t : ℝ) (n i : ℕ) : ℝ :=
  s + (t - s) * i / (n + 1)

theorem uniformGrid_zero (s t : ℝ) (n : ℕ) : uniformGrid s t n 0 = s := by
  simp [uniformGrid]

theorem uniformGrid_end (s t : ℝ) (n : ℕ) : uniformGrid s t n (n+1) = t := by
  unfold uniformGrid
  push_cast
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hn]
  ring

theorem uniformGrid_monotone {s t : ℝ} (hst : s ≤ t) (n : ℕ) :
    Monotone (uniformGrid s t n) := by
  intro i j hij
  unfold uniformGrid
  gcongr

theorem uniformGrid_step (s t : ℝ) (n i : ℕ) :
    uniformGrid s t n (i+1) - uniformGrid s t n i = (t-s)/(n+1) := by
  unfold uniformGrid
  push_cast
  ring

section Measure

variable {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {F : Filtration ℝ ‹MeasurableSpace Ω›} {M : ℝ → Ω → ℝ}

omit [IsProbabilityMeasure μ] in
private theorem increment_memLp {p : ℝ≥0∞} (hM : ∀ t, MemLp (M t) p μ) (s t : ℝ) :
    MemLp (increment M s t) p μ := (hM t).sub (hM s)

omit [IsProbabilityMeasure μ] in
private theorem real_sq_integrable {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    Integrable (fun x ↦ f x ^ 2) μ := by
  simp only [pow_two]
  exact hf.integrable_mul hf

omit [IsProbabilityMeasure μ] in
/-- The conditional mean of a martingale increment is genuinely zero. -/
theorem increment_condExp_zero (hM : Martingale M F μ) {s t : ℝ} (hst : s ≤ t) :
    μ[increment M s t | F s] =ᵐ[μ] (0 : Ω → ℝ) := by
  have he := condExp_sub (hM.integrable t) (hM.integrable s) (F s)
  refine he.trans ?_
  filter_upwards [hM.condExp_ae_eq hst, hM.condExp_ae_eq (le_refl s)] with x ht hs
  simp only [Pi.sub_apply] at *
  simp [ht, hs]

private theorem setIntegral_mul_increment_zero (hM : Martingale M F μ)
    {s t : ℝ} (hst : s ≤ t) {G : Ω → ℝ}
    (hG : StronglyMeasurable[F s] G) (hI : Integrable (G * increment M s t) μ)
    {A : Set Ω} (hA : MeasurableSet[F s] A) :
    ∫ ω in A, G ω * increment M s t ω ∂μ = 0 := by
  have hΔ : Integrable (increment M s t) μ := (hM.integrable t).sub (hM.integrable s)
  have hp := condExp_mul_of_stronglyMeasurable_left hG hI hΔ
  have hzero := increment_condExp_zero hM hst
  have he : μ[G * increment M s t | F s] =ᵐ[μ] (0 : Ω → ℝ) := by
    filter_upwards [hp, hzero] with ω hω hz
    simp [hω, hz]
  change (∫ ω in A, (G * increment M s t) ω ∂μ) = 0
  rw [← setIntegral_condExp (F.le s) hI hA]
  calc
    _ = ∫ _ in A, (0 : ℝ) ∂μ := setIntegral_congr_ae (F.le s A hA) (he.mono fun _ h _ ↦ h)
    _ = 0 := by simp

end Measure

end TruthMines.Core.Probability.Martingale
