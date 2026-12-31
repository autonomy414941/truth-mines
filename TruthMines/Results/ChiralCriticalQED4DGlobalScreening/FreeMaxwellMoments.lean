/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.FreeMaxwellNormalization
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Exact finite Gaussian moments and the frozen free-Maxwell MGF

The independent mode law is the one obtained by the preceding
Lebesgue normalization, not a separately postulated Gaussian. Every
linear field-strength test has the exact centered Gaussian second
moment and Laplace transform.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology
open TruthMines.Core.MeasureTheory.GaugeTheory

section GaussianModes

variable {ι : Type*} [Fintype ι]

/-- Variance of the actual scalar linear combination of independent
positive Gaussian modes. -/
def modeSumVariance (a : ι → ℝ) (ha : ∀ i, 0 < a i) (k : ι → ℝ) : NNReal :=
  ⟨∑ i, (k i)^2 * (positiveModeVariance (a i) (ha i) : ℝ),
    Finset.sum_nonneg fun _i _ ↦ mul_nonneg (sq_nonneg _) (NNReal.coe_nonneg _)⟩

theorem positiveMode_isProbability (a : ℝ) (ha : 0 < a) :
    IsProbabilityMeasure (normalModeMeasure a) := by
  rw [normalModeMeasure, dite_eq_left ha]
  infer_instance

/-- The exact Gaussian Laplace transform for the genuine independent
mode probability measure. -/
theorem modeSum_mgf (a : ι → ℝ) (ha : ∀ i, 0 < a i) (k : ι → ℝ) :
    mgf (fun y : ι → ℝ ↦ ∑ i, k i * y i)
      (Measure.pi (fun i ↦ normalModeMeasure (a i))) =
      mgf id (gaussianReal 0 (modeSumVariance a ha k)) := by
  have (i : ι) : IsProbabilityMeasure (normalModeMeasure (a i)) :=
    positiveMode_isProbability (a i) (ha i)
  funext t
  rw [mgf_id_gaussianReal]
  unfold mgf
  have he : (fun y : ι → ℝ ↦ Real.exp (t * ∑ i, k i * y i)) =
      fun y ↦ ∏ i, Real.exp ((t * k i) * y i) := by
    funext y
    rw [Finset.mul_sum, Real.exp_sum]
    congr 1
    funext i
    congr 1
    ring
  rw [he]
  rw [integral_fintype_prod_eq_prod (f := fun i (x : ℝ) ↦ Real.exp ((t*k i)*x))]
  have hscalar (i : ι) :
      (∫ x : ℝ, Real.exp ((t * k i) * x) ∂normalModeMeasure (a i)) =
        Real.exp (((positiveModeVariance (a i) (ha i) : NNReal) : ℝ) * (t*k i)^2 / 2) := by
    rw [normalModeMeasure, dite_eq_left (ha i)]
    have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := positiveModeVariance (a i) (ha i))) (t*k i)
    simpa [mgf] using h
  simp_rw [hscalar, ← Real.exp_sum]
  congr 1
  change (∑ i : ι, (positiveModeVariance (a i) (ha i) : ℝ) * (t*k i)^2 / 2) =
    0 * t + (∑ i : ι, (k i)^2 * (positiveModeVariance (a i) (ha i) : ℝ)) * t^2 / 2
  rw [zero_mul, zero_add, Finset.sum_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

theorem modeSum_secondMoment (a : ι → ℝ) (ha : ∀ i, 0 < a i) (k : ι → ℝ) :
    (∫ y : ι → ℝ, (∑ i, k i * y i)^2 ∂Measure.pi (fun i ↦ normalModeMeasure (a i))) =
      (modeSumVariance a ha k : ℝ) := by
  let X : (ι → ℝ) → ℝ := fun y ↦ ∑ i, k i * y i
  let μ := Measure.pi (fun i ↦ normalModeMeasure (a i))
  let ν := gaussianReal 0 (modeSumVariance a ha k)
  have (i : ι) : IsProbabilityMeasure (normalModeMeasure (a i)) :=
    positiveMode_isProbability (a i) (ha i)
  have : IsProbabilityMeasure μ := inferInstance
  have hmgf : mgf X μ = mgf id ν := modeSum_mgf a ha k
  have hset : integrableExpSet X μ = Set.univ := by
    apply Set.eq_univ_of_forall
    intro t
    change Integrable (fun y ↦ Real.exp (t * X y)) μ
    apply (mgf_pos_iff (X := X) (μ := μ) (t := t)).mp
    rw [hmgf, mgf_id_gaussianReal]
    exact Real.exp_pos _
  have h₁ := iteratedDeriv_mgf_zero (X := X) (μ := μ) (by rw [hset, interior_univ]; trivial) 2
  have h₂ := iteratedDeriv_mgf_zero (X := id) (μ := ν)
    (by change 0 ∈ interior (integrableExpSet id (gaussianReal 0 _)); simp) 2
  rw [hmgf, h₂] at h₁
  have hvar := variance_id_gaussianReal (μ := 0) (v := modeSumVariance a ha k)
  rw [variance_eq_integral measurable_id.aemeasurable] at hvar
  simp only [id_eq, integral_id_gaussianReal, sub_zero] at hvar
  change (∫ y, X y ^ 2 ∂μ) = _
  calc
    _ = ∫ x : ℝ, x^2 ∂ν := h₁.symm
    _ = _ := by simpa using hvar

end GaussianModes

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

/-- For a measurable nonnegative observable independent of the
harmonic coordinates, the original normalized real expectation
agrees exactly with the genuine mode probability expectation. -/
theorem freeMaxwellExpectation_modes_nonneg (e₀ ξ : ℝ) (he : 0 < e₀)
    (a : MeanZeroModeIndex L → ℝ) (ha : ∀ i, 0 < a i)
    (b : OrthonormalBasis (MeanZeroModeIndex L) ℝ (meanZeroLinkEuclidean L))
    (hQ : ∀ y, maxwellAction (WithLp.ofLp (b.repr.symm (WithLp.toLp 2 y) : LinkEuclidean L)) +
        gaugeFixingAction ξ (WithLp.ofLp (b.repr.symm (WithLp.toLp 2 y) : LinkEuclidean L)) =
          ∑ i, a i * (y i)^2)
    (O : NoncompactGaugeConfig L → ℝ) (o : (MeanZeroModeIndex L → ℝ) → ℝ)
    (hO : Measurable O) (ho : Measurable o) (hn : ∀ A, 0 ≤ O A)
    (hOo : ∀ z, O (maxwellModeChart b z) = o z.2) :
    freeMaxwellExpectation L e₀ ξ O = ∫ y, o y ∂Measure.pi (fun i ↦ normalModeMeasure (a i)) := by
  obtain ⟨C,hC,hCf,hformula⟩ := freeMaxwell_lintegral_modes e₀ ξ he a ha b hQ
  have (i : MeanZeroModeIndex L) : IsProbabilityMeasure (normalModeMeasure (a i)) :=
    positiveMode_isProbability (a i) (ha i)
  have : IsProbabilityMeasure (Measure.pi (fun i ↦ normalModeMeasure (a i))) := inferInstance
  have ho₀ (y) : 0 ≤ o y := by rw [← hOo (0,y)]; exact hn _
  have hw : Continuous (freeMaxwellBoltzmannWeight L ξ) :=
    Real.continuous_exp.comp ((continuous_maxwellAction (L := L)).add
      (continuous_gaugeFixingAction (L := L) ξ)).neg
  have hden := hformula (fun _ ↦ 1) (fun _ ↦ 1) measurable_const (fun _ ↦ rfl)
  simp only [mul_one, lintegral_const, measure_univ] at hden
  have hw₀ (A : NoncompactGaugeConfig L) : 0 ≤ freeMaxwellBoltzmannWeight L ξ A := Real.exp_nonneg _
  have hden' : freeMaxwellPartitionFunction L e₀ ξ = C.toReal := by
    unfold freeMaxwellPartitionFunction
    rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall hw₀) hw.aestronglyMeasurable, hden]
  have hprod (A : NoncompactGaugeConfig L) : 0 ≤ freeMaxwellBoltzmannWeight L ξ A * O A :=
    mul_nonneg (hw₀ A) (hn A)
  have hpmeas : Measurable (fun A ↦ freeMaxwellBoltzmannWeight L ξ A * O A) := hw.measurable.mul hO
  unfold freeMaxwellExpectation
  rw [hden', integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall hprod) hpmeas.aestronglyMeasurable]
  have hnum := hformula (fun A ↦ ENNReal.ofReal (O A)) (fun y ↦ ENNReal.ofReal (o y))
    ho.ennreal_ofReal (fun z ↦ congrArg ENNReal.ofReal (hOo z))
  simp_rw [ENNReal.ofReal_mul (hw₀ _)]
  rw [hnum, ENNReal.toReal_mul, mul_div_cancel_left₀ _ (ENNReal.toReal_pos hC.ne' hCf.ne).ne']
  exact (integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall ho₀) ho.aestronglyMeasurable).symm

/-- The original field-strength pairing is a linear functional. -/
def fieldStrengthPairingLinear (f : Site4D L → Fin 4 → Fin 4 → ℝ) :
    NoncompactGaugeConfig L →ₗ[ℝ] ℝ where
  toFun := fieldStrengthPairing f
  map_add' A B := by
    simp only [fieldStrengthPairing, fieldStrength_add, mul_add, Finset.sum_add_distrib]
  map_smul' r A := by
    change fieldStrengthPairing f (r • A) = r * fieldStrengthPairing f A
    simp only [fieldStrengthPairing, fieldStrength_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun μ _ ↦
      Finset.sum_congr rfl fun ν _ ↦ ?_
    ring

theorem fieldStrengthPairingLinear_harmonic (f : Site4D L → Fin 4 → Fin 4 → ℝ)
    (c : Fin 4 → ℝ) :
    fieldStrengthPairingLinear f (harmonicEmbedding L c) = 0 := by
  change fieldStrengthPairing f (fun p ↦ c p.2) = 0
  simp [fieldStrengthPairing, fieldStrength_harmonic]

/-- Restrict a linear observable to the actual eigenmode coordinates. -/
def modeLinear (b : OrthonormalBasis (MeanZeroModeIndex L) ℝ (meanZeroLinkEuclidean L))
    (ℓ : NoncompactGaugeConfig L →ₗ[ℝ] ℝ) : (MeanZeroModeIndex L → ℝ) →ₗ[ℝ] ℝ where
  toFun y := ℓ (maxwellModeChart b (0,y))
  map_add' x y := by
    rw [← map_add, ← map_add]
    congr
    simp
  map_smul' r y := by
    rw [← map_smul, ← map_smul]
    congr
    simp

theorem modeLinear_expansion (b : OrthonormalBasis (MeanZeroModeIndex L) ℝ (meanZeroLinkEuclidean L))
    (ℓ : NoncompactGaugeConfig L →ₗ[ℝ] ℝ) (y : MeanZeroModeIndex L → ℝ) :
    modeLinear b ℓ y = ∑ i, modeLinear b ℓ (Pi.single i 1) * y i := by
  have hy : (∑ i : MeanZeroModeIndex L, y i • Pi.single i (1 : ℝ)) = y := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [← hy, map_sum]
  simp only [map_smul, smul_eq_mul]
  -- The original right-hand coordinates are unchanged by the basis sum.
  rw [hy]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

theorem linearObservable_eq_modes
    (b : OrthonormalBasis (MeanZeroModeIndex L) ℝ (meanZeroLinkEuclidean L))
    (ℓ : NoncompactGaugeConfig L →ₗ[ℝ] ℝ) (hℓ : ∀ c, ℓ (harmonicEmbedding L c) = 0)
    (z : MaxwellChartSpace L) :
    ℓ (maxwellModeChart b z) = ∑ i, modeLinear b ℓ (Pi.single i 1) * z.2 i := by
  rw [← modeLinear_expansion b ℓ]
  change ℓ (maxwellModeChart b z) = ℓ (maxwellModeChart b (0,z.2))
  rw [maxwellModeChart_apply, maxwellModeChart_apply, map_add, map_add,
    hℓ, hℓ, zero_add]

/-- The free law has the exact moment-generating relation for any
linear observable that annihilates the harmonic modes. -/
theorem freeMaxwell_linear_mgf (e₀ ξ : ℝ) (he : 0 < e₀) (hξ : 0 < ξ)
    (ℓ : NoncompactGaugeConfig L →ₗ[ℝ] ℝ)
    (hℓ : ∀ c, ℓ (harmonicEmbedding L c) = 0) :
    freeMaxwellExpectation L e₀ ξ (fun A ↦ Real.exp (ℓ A)) =
      Real.exp ((1 / 2 : ℝ) * freeMaxwellExpectation L e₀ ξ (fun A ↦ (ℓ A)^2)) := by
  obtain ⟨a,b,ha,hQ⟩ := meanZeroMaxwell_positive_modes (L := L) ξ hξ
  let k := fun i ↦ modeLinear b ℓ (Pi.single i 1)
  let X : (MeanZeroModeIndex L → ℝ) → ℝ := fun y ↦ ∑ i, k i * y i
  have hX : Continuous X := by unfold X; fun_prop
  have hℓc : Continuous ℓ := ℓ.continuous_of_finiteDimensional
  have hXeq (z : MaxwellChartSpace L) : ℓ (maxwellModeChart b z) = X z.2 :=
    linearObservable_eq_modes b ℓ hℓ z
  have hsec : freeMaxwellExpectation L e₀ ξ (fun A ↦ (ℓ A)^2) = (modeSumVariance a ha k : ℝ) := by
    exact (freeMaxwellExpectation_modes_nonneg e₀ ξ he a ha b hQ
      (fun A ↦ (ℓ A)^2) (fun y ↦ (X y)^2)
      (hℓc.pow 2).measurable (hX.pow 2).measurable (fun _ ↦ sq_nonneg _)
      (fun z ↦ congrArg (fun v : ℝ ↦ v^2) (hXeq z))).trans (modeSum_secondMoment a ha k)
  rw [hsec]
  refine (freeMaxwellExpectation_modes_nonneg e₀ ξ he a ha b hQ
    (fun A ↦ Real.exp (ℓ A)) (fun y ↦ Real.exp (X y))
    (Real.continuous_exp.comp hℓc).measurable (Real.continuous_exp.comp hX).measurable
    (fun _ ↦ Real.exp_nonneg _) (fun z ↦ congrArg Real.exp (hXeq z))).trans ?_
  have hm := congrFun (modeSum_mgf a ha k) 1
  rw [mgf_id_gaussianReal] at hm
  simp only [mgf, one_mul, one_pow, mul_one, zero_add] at hm
  exact hm.trans (congrArg Real.exp (by ring))

/-- The exact factor-one free Maxwell MGF on the original frozen
field-strength test. -/
theorem freeMaxwell_fieldStrength_mgf (e₀ ξ : ℝ) (he : 0 < e₀) (hξ : 0 < ξ)
    (f : Site4D L → Fin 4 → Fin 4 → ℝ) :
    freeMaxwellExpectation L e₀ ξ (fun A ↦ Real.exp (fieldStrengthPairing f A)) =
      Real.exp ((1 / 2 : ℝ) * freeMaxwellExpectation L e₀ ξ
        (fun A ↦ (fieldStrengthPairing f A)^2)) :=
  freeMaxwell_linear_mgf e₀ ξ he hξ (fieldStrengthPairingLinear f)
    (fieldStrengthPairingLinear_harmonic f)

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
