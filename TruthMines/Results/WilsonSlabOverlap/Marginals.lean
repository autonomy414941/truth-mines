module

public import TruthMines.Results.WilsonSlabOverlap.Exchange

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonSlabOverlap

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory

open Filter Set
open scoped ENNReal Quaternion RealInnerProductSpace

theorem compactInt {X E : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [NormedAddCommGroup E] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → E} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

variable {n : ℕ} [NeZero n]

theorem normalize_conditional (b : ℝ) (U : Field n) :
    ∫ V, conditionalWeight b U V ∂dg n = 1 := by
  unfold conditionalWeight
  rw [integral_div]
  exact div_self (fiberMass_pos b U).ne'

theorem integrate_pair (b : ℝ) (f : Pair n → ℝ)
    (h : Integrable (fun p => replicaDensity b p * f p) ((dg n).prod (dg n))) :
    ∫ p, f p ∂replicaLaw n b =
      ∫ U, ∫ W, conditionalWeight b U W * f (U, W) ∂dg n ∂wilsonMeasure 2 (box n) b := by
  have hf : AEMeasurable (fun p : Pair n => ENNReal.ofReal (replicaDensity b p))
      ((dg n).prod (dg n)) :=
    (ENNReal.continuous_ofReal.comp (replicaDensity_continuous b)).aemeasurable
  rw [replicaLaw, integral_withDensity_eq_integral_toReal_smul₀ hf
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (replicaDensity_pos _ _).le, smul_eq_mul]
  rw [integral_prod _ h, integral_wilsonMeasure, wilsonExpectation, ← integral_div]
  apply integral_congr_ae
  refine Eventually.of_forall fun U => ?_
  dsimp only
  rw [← integral_mul_const, ← integral_div]
  apply integral_congr_ae
  refine Eventually.of_forall fun W => ?_
  change boltzmannWeight b U / _ * conditionalWeight b U W * f (U,W) = _
  ring

theorem pair_finite (n : ℕ) [NeZero n] (b : ℝ) : IsFiniteMeasure (replicaLaw n b) :=
  isFiniteMeasure_withDensity_ofReal (compactInt (replicaDensity_continuous b)).hasFiniteIntegral

theorem first_law (n : ℕ) [NeZero n] (b : ℝ) :
    MeasurePreserving Prod.fst (replicaLaw n b) (wilsonMeasure 2 (box n) b) := by
  have := pair_finite n b
  refine ⟨measurable_fst, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply measurable_fst hs]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change (replicaLaw n b).real _ = (wilsonMeasure 2 (box n) b).real _
  rw [← integral_indicator_one (measurable_fst hs), ← integral_indicator_one hs]
  have h : Integrable (fun p : Pair n => replicaDensity b p *
      (Prod.fst ⁻¹' s).indicator (1 : Pair n → ℝ) p) ((dg n).prod (dg n)) := by
    simpa [← Set.indicator_mul_right] using
      (compactInt (μ:=(dg n).prod (dg n)) (replicaDensity_continuous b)).indicator (measurable_fst hs)
  rw [integrate_pair b _ h]
  apply integral_congr_ae
  refine Eventually.of_forall fun U => ?_
  by_cases hU : U ∈ s
  · simp [hU, normalize_conditional]
  · simp [hU]

instance replica_prob (n : ℕ) [NeZero n] (b : ℝ) : IsProbabilityMeasure (replicaLaw n b) := by
  constructor
  have := congrArg (fun μ => μ Set.univ) (first_law n b).map_eq
  simpa [Measure.map_apply measurable_fst] using this

theorem second_law (n : ℕ) [NeZero n] (b : ℝ) :
    MeasurePreserving secondField (replicaLaw n b) (wilsonMeasure 2 (box n) b) :=
  (first_law n b).comp (exchange_law b)

def spinPair (x : Site4D (box n)) (p : Pair n) : ℝ :=
  overlap p.1 (secondField p) x

theorem continuous_spinPair (x : Site4D (box n)) : Continuous (spinPair x) := by
  unfold spinPair
  simp_rw [overlap_eq]
  have he : Continuous (fun U : Field n => U (x,0)) := continuous_apply (x,0)
  exact (continuous_quat.comp (he.comp continuous_fst)).inner
    (𝕜:=ℝ) (continuous_quat.comp (he.comp continuous_secondField))

theorem abs_spinPair_le (x : Site4D (box n)) (p : Pair n) : |spinPair x p| ≤ 1 := by
  rw [spinPair, overlap_eq]
  exact (abs_real_inner_le_norm _ _).trans (by simp)

theorem pair_integral (b : ℝ) (x y : Site4D (box n)) :
    ∫ p, spinPair x p * spinPair y p ∂replicaLaw n b = overlapCorrelation b x y :=
  integrate_pair b _ (compactInt ((replicaDensity_continuous b).mul
    ((continuous_spinPair x).mul (continuous_spinPair y))))

end TruthMines.Results.WilsonSlabOverlap
