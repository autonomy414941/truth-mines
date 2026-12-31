module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Deterministic quadratic variation of a square-integrable martingale

Set-integral Pythagoras for actual martingale increments on finite
deterministic time partitions. A deterministic limit of the squared
increments implies the conditional second-moment identity. This is
the regular deterministic-clock case used in Lévy's characterization;
we do not construct quadratic variation for general local martingales.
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

/-- Literal sum of squared process increments over the uniform partition. -/
def uniformQuadraticVariation (M : ℝ → Ω → ℝ) (s t : ℝ) (n : ℕ) : Ω → ℝ :=
  fun ω ↦ ∑ i ∈ Finset.range (n+1),
    (increment M (uniformGrid s t n i) (uniformGrid s t n (i+1)) ω)^2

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

private theorem setIntegral_increment_sq_add (hM : Martingale M F μ)
    (h2 : ∀ t, MemLp (M t) 2 μ) {a s t : ℝ} (has : a ≤ s) (hst : s ≤ t)
    {A : Set Ω} (hA : MeasurableSet[F a] A) :
    (∫ ω in A, (increment M a t ω)^2 ∂μ) =
      (∫ ω in A, (increment M a s ω)^2 ∂μ) +
      ∫ ω in A, (increment M s t ω)^2 ∂μ := by
  have hsG : StronglyMeasurable[F s] (increment M a s) :=
    (hM.stronglyMeasurable s).sub ((hM.stronglyMeasurable a).mono (F.mono has))
  have hGs := increment_memLp h2 a s
  have hGt := increment_memLp h2 s t
  have hp := hGs.integrable_mul hGt
  have hcross := setIntegral_mul_increment_zero hM hst hsG hp (F.mono has A hA)
  have h1 := (real_sq_integrable hGs).integrableOn (s := A)
  have h2' := (real_sq_integrable hGt).integrableOn (s := A)
  have h3 := (hp.const_mul 2).integrableOn (s := A)
  have he (ω : Ω) : increment M a t ω ^ 2 =
      (increment M a s ω ^ 2 + increment M s t ω ^ 2) +
        2 * (increment M a s ω * increment M s t ω) := by
    unfold increment; ring
  simp_rw [he]
  change (∫ ω in A, ((fun x ↦ increment M a s x ^ 2) + (fun x ↦ increment M s t x ^ 2)) ω +
      (fun x ↦ 2 * (increment M a s * increment M s t) x) ω ∂μ) = _
  rw [integral_add (h1.add h2') h3]
  simp only [Pi.add_apply]
  rw [integral_add h1 h2', integral_const_mul]
  change _ + 2 * (∫ ω in A, increment M a s ω * increment M s t ω ∂μ) = _
  rw [hcross, mul_zero, add_zero]

private theorem setIntegral_grid_sq_sum (hM : Martingale M F μ)
    (h2 : ∀ t, MemLp (M t) 2 μ) {s t : ℝ} (hst : s ≤ t)
    {A : Set Ω} (hA : MeasurableSet[F s] A) (n k : ℕ) :
    (∫ ω in A, (increment M s (uniformGrid s t n k) ω)^2 ∂μ) =
      ∑ i ∈ Finset.range k, ∫ ω in A,
        (increment M (uniformGrid s t n i) (uniformGrid s t n (i+1)) ω)^2 ∂μ := by
  induction k with
  | zero => simp [uniformGrid_zero, increment]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hs : s ≤ uniformGrid s t n k := by
      calc
        s = uniformGrid s t n 0 := (uniformGrid_zero s t n).symm
        _ ≤ _ := uniformGrid_monotone hst n (Nat.zero_le k)
    exact setIntegral_increment_sq_add hM h2 hs
      (uniformGrid_monotone hst n (Nat.le_succ k)) hA

/-- Conditional orthogonality of all the increments: the integral of the
squared total increment over any past event equals the integral of the
literal quadratic-variation sum. No conditional variance is assumed. -/
theorem setIntegral_uniformQuadraticVariation (hM : Martingale M F μ)
    (h2 : ∀ t, MemLp (M t) 2 μ) {s t : ℝ} (hst : s ≤ t)
    {A : Set Ω} (hA : MeasurableSet[F s] A) (n : ℕ) :
    ∫ ω in A, uniformQuadraticVariation M s t n ω ∂μ =
      ∫ ω in A, (increment M s t ω)^2 ∂μ := by
  have h := setIntegral_grid_sq_sum hM h2 hst hA n (n+1)
  rw [uniformGrid_end] at h
  unfold uniformQuadraticVariation
  rw [integral_finsetSum]
  · exact h.symm
  · intro i _
    exact (real_sq_integrable (increment_memLp h2 _ _)).integrableOn

omit [IsProbabilityMeasure μ] in
private theorem uniformQuadraticVariation_integrable
    (h2 : ∀ t, MemLp (M t) 2 μ) (s t : ℝ) (n : ℕ) :
    Integrable (uniformQuadraticVariation M s t n) μ := by
  apply integrable_finsetSum
  intro i _
  exact real_sq_integrable (increment_memLp h2 _ _)

/-- Deterministic quadratic variation in mean absolute error, for every
subinterval of [a,b]. Integrability of the absolute errors is part of
the predicate; the L² partition convergence in the regular Lévy
characterization implies it. -/
def HasDeterministicQuadraticVariation (M : ℝ → Ω → ℝ) (μ : Measure Ω)
    (v : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ s t, s ∈ Icc a b → t ∈ Icc a b → s ≤ t →
    (∀ n, Integrable (fun ω ↦ |uniformQuadraticVariation M s t n ω - (v t - v s)|) μ) ∧
    Tendsto (fun n : ℕ ↦ ∫ ω, |uniformQuadraticVariation M s t n ω - (v t - v s)| ∂μ)
      atTop (𝓝 0)

/-- A deterministic partition limit gives the actual conditional second
moment of every increment. -/
theorem increment_sq_condExp_eq_clock (hM : Martingale M F μ)
    (h2 : ∀ t, MemLp (M t) 2 μ) {s t : ℝ} (hst : s ≤ t) {d : ℝ}
    (hQV : Tendsto (fun n : ℕ ↦ ∫ ω, |uniformQuadraticVariation M s t n ω - d| ∂μ) atTop (𝓝 0)) :
    μ[(fun ω ↦ (increment M s t ω)^2) | F s] =ᵐ[μ] (fun _ ↦ d) := by
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (real_sq_integrable (increment_memLp h2 s t))
  · intro A _ _
    exact (integrable_const d).integrableOn
  · intro A hA _
    have hAm : MeasurableSet A := F.le s A hA
    let x : ℝ := (∫ ω in A, (increment M s t ω)^2 ∂μ) - ∫ _ in A, d ∂μ
    have hb (n : ℕ) : |x| ≤ ∫ ω, |uniformQuadraticVariation M s t n ω - d| ∂μ := by
      have hi : Integrable (fun ω ↦ uniformQuadraticVariation M s t n ω - d) μ :=
        (uniformQuadraticVariation_integrable h2 s t n).sub (integrable_const d)
      rw [show x = ∫ ω in A, (uniformQuadraticVariation M s t n ω - d) ∂μ by
        dsimp only [x]
        rw [integral_sub (uniformQuadraticVariation_integrable h2 s t n).integrableOn
          (integrable_const d).integrableOn, setIntegral_uniformQuadraticVariation hM h2 hst hA]]
      exact (abs_integral_le_integral_abs).trans
        (setIntegral_le_integral hi.abs (Eventually.of_forall fun _ ↦ abs_nonneg _))
    have h := le_of_tendsto_of_tendsto tendsto_const_nhds hQV (Eventually.of_forall hb)
    have hz : x = 0 := abs_nonpos_iff.mp h
    exact (sub_eq_zero.mp hz).symm
  · exact stronglyMeasurable_const.aestronglyMeasurable

end Measure

end TruthMines.Core.Probability.Martingale
