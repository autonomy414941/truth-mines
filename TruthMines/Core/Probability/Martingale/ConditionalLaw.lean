module

public import TruthMines.Core.Probability.Martingale.GaussianLaw
public import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# The actual Gaussian law and independence of the past

Under the regular deterministic-clock hypotheses of the characteristic
theorem, every past-event restriction pushes forward to the Gaussian
law multiplied by the mass of that event. Thus the increment is
Gaussian and independent of the full past filtration.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal ProbabilityTheory Topology

noncomputable section

namespace TruthMines.Core.Probability.Martingale

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {F : Filtration ℝ mΩ} {M : ℝ → Ω → ℝ} {v : ℝ → ℝ}

omit [IsProbabilityMeasure μ] in
private theorem increment_measurable (hM : Martingale M F μ) (s t : ℝ) :
    Measurable (increment M s t) :=
  ((hM.stronglyMeasurable t).mono (F.le t)).measurable.sub
    ((hM.stronglyMeasurable s).mono (F.le s)).measurable

/-- Recover the actual restricted Gaussian law from the full
conditional characteristic identity, independent of its derivation. -/
theorem conditional_gaussian_law_of_characteristic (hM : Martingale M F μ)
    {s t : ℝ} (hd : 0 ≤ v t-v s) {A : Set Ω}
    (hCharacteristic : ∀ u : ℝ,
      (∫ ω in A, BoundedContinuousFunction.innerProbChar u (increment M s t ω) ∂μ) =
        Real.exp (-(u^2*(v t-v s)/2)) • ((μ.real A : ℝ) : ℂ)) :
    Measure.map (increment M s t) (μ.restrict A) =
      μ A • gaussianReal 0 ((v t-v s).toNNReal) := by
  let ν := gaussianReal 0 ((v t-v s).toNNReal)
  have hm := increment_measurable hM s t
  have : IsFiniteMeasure (μ A • ν) := ν.smul_finite (measure_ne_top μ A)
  change Measure.map (increment M s t) (μ.restrict A) = μ A • ν
  apply Measure.ext_of_charFun
  funext u
  have hφ : Continuous (BoundedContinuousFunction.innerProbChar u) := (BoundedContinuousFunction.innerProbChar u).continuous
  have hchar : charFun (Measure.map (increment M s t) (μ.restrict A)) u =
      ∫ ω in A, BoundedContinuousFunction.innerProbChar u (increment M s t ω) ∂μ := by
    simp_rw [charFun_apply_real, ← Complex.ofReal_mul, ← innerProbChar_real_apply]
    exact integral_map hm.aemeasurable hφ.aestronglyMeasurable
  rw [hchar, hCharacteristic u]
  have hscale : charFun (μ A • ν) u = (μ A).toReal • charFun ν u := by
    rw [charFun_apply_real, integral_smul_measure, charFun_apply_real]
  rw [hscale, show charFun ν u = (Real.exp (-(u^2*(v t-v s)/2)) : ℝ) from ?_]
  · rw [Complex.real_smul, Complex.real_smul, measureReal_def, mul_comm]
  · dsimp only [ν]
    rw [charFun_gaussianReal, Complex.ofReal_exp]
    congr 1
    push_cast
    rw [Real.coe_toNNReal _ hd, Complex.ofReal_sub]
    ring

/-- Conditional Gaussianity as an equality of actual measures. This
includes zero clock increments, for which Mathlib's variance-zero
Gaussian is the Dirac measure. -/
theorem conditional_gaussian_increment_law (hM : Martingale M F μ)
    (h4 : ∀ t, MemLp (M t) 4 μ)
    {a b : ℝ} (hcont : ContinuousOn v (Icc a b))
    (hQV : HasDeterministicQuadraticVariation M μ v a b)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t)
    (hFourthLimit : Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range (n+1), ∫ ω,
      (increment M (uniformGrid s t n i) (uniformGrid s t n (i+1)) ω)^4 ∂μ) atTop (𝓝 0))
    {A : Set Ω} (hA : MeasurableSet[F s] A) :
    Measure.map (increment M s t) (μ.restrict A) =
      μ A • gaussianReal 0 ((v t-v s).toNNReal) := by
  exact conditional_gaussian_law_of_characteristic hM (clock_increment_nonneg hM h4 hQV hs ht hst)
    (conditional_gaussian_characteristic hM h4 hcont hQV hs ht hst hFourthLimit hA)

/-- The unconditional Gaussian law, derived from the past event univ. -/
theorem gaussian_increment_law (hM : Martingale M F μ)
    (h4 : ∀ t, MemLp (M t) 4 μ)
    {a b : ℝ} (hcont : ContinuousOn v (Icc a b))
    (hQV : HasDeterministicQuadraticVariation M μ v a b)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t)
    (hFourthLimit : Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range (n+1), ∫ ω,
      (increment M (uniformGrid s t n i) (uniformGrid s t n (i+1)) ω)^4 ∂μ) atTop (𝓝 0)) :
    Measure.map (increment M s t) μ = gaussianReal 0 ((v t-v s).toNNReal) := by
  simpa using conditional_gaussian_increment_law hM h4 hcont hQV hs ht hst hFourthLimit
    (A := Set.univ) MeasurableSet.univ

/-- A restricted Gaussian law on every past event gives the native
independence between the increment and the whole past. -/
theorem gaussian_increment_indep_of_restricted_law (hM : Martingale M F μ)
    {s t : ℝ}
    (hLaw : ∀ A, MeasurableSet[F s] A →
      Measure.map (increment M s t) (μ.restrict A) =
        μ A • gaussianReal 0 ((v t-v s).toNNReal)) :
    Indep (F s) (MeasurableSpace.comap (increment M s t) (borel ℝ)) μ := by
  apply (indep_iff_forall_indepSet μ).mpr
  intro A U hA hU
  obtain ⟨D, hD, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hU
  have hAm := F.le s A hA
  have hm := increment_measurable hM s t
  have hDm := hm hD
  apply (indepSet_iff_measure_inter_eq_mul hAm hDm μ).mpr
  have h1 := congrArg (fun ν : Measure ℝ ↦ ν D)
    (hLaw A hA)
  have h2 := congrArg (fun ν : Measure ℝ ↦ ν D)
    (show Measure.map (increment M s t) μ = gaussianReal 0 ((v t-v s).toNNReal) from by
      simpa using hLaw univ MeasurableSet.univ)
  rw [Measure.map_apply hm hD, Measure.restrict_apply hDm, Measure.smul_apply, smul_eq_mul] at h1
  rw [Measure.map_apply hm hD] at h2
  rw [inter_comm]
  exact h1.trans (by rw [← h2])

/-- The increment σ-algebra is independent of the entire past filtration,
in Mathlib's native independence predicate. -/
theorem gaussian_increment_indep_past (hM : Martingale M F μ)
    (h4 : ∀ t, MemLp (M t) 4 μ)
    {a b : ℝ} (hcont : ContinuousOn v (Icc a b))
    (hQV : HasDeterministicQuadraticVariation M μ v a b)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t)
    (hFourthLimit : Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range (n+1), ∫ ω,
      (increment M (uniformGrid s t n i) (uniformGrid s t n (i+1)) ω)^4 ∂μ) atTop (𝓝 0)) :
    Indep (F s) (MeasurableSpace.comap (increment M s t) (borel ℝ)) μ := by
  exact gaussian_increment_indep_of_restricted_law hM
    (fun _ hA ↦ conditional_gaussian_increment_law hM h4 hcont hQV hs ht hst hFourthLimit hA)

end TruthMines.Core.Probability.Martingale
