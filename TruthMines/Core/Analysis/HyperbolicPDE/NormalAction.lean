module

public import TruthMines.Core.Analysis.HyperbolicPDE.NormalSlice
public import TruthMines.Core.Analysis.HyperbolicPDE.SmoothWave
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The spacetime metric action in a normal slicing

The raised time/spatial covector is an actual tangent vector of the Lorentzian manifold.
Its contraction with the metric recovers the covector on adapted tangent vectors.
The time-weighted kinetic term and spatial cometric in the variational wave equation
are derived from this contraction rather than assumed as an unidentified coefficient law.
-/

@[expose] public section
noncomputable section

open Bundle Filter MeasureTheory Set
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Core.Analysis.HyperbolicPDE.NormalSpacelikeSlices

variable {E H M F K S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  [TopologicalSpace S] [ChartedSpace K S] [IsManifold J ∞ S] [FiniteDimensional ℝ F]
  {g : LorentzianMetric I M} (Q : NormalSpacelikeSlices I J (S := S) g)

/-- The metric dual of time/spatial covector components on adapted tangent vectors. -/
def adaptedGradient (t : ℝ) (x : S) (τ : ℝ) (ξ : SliceCovector J x) :
    TangentSpace I (Q.slice t x) :=
  (-τ / Q.lapse t x ^ 2) • sliceTimeVector I Q.slice t x +
    mfderiv J I (Q.slice t) x ((spacelikeFlatEquiv I J g (Q.slice t) x (Q.spacelike t x)).symm ξ)

private theorem lower_sharp (t : ℝ) (x : S) (ξ : SliceCovector J x) :
    g.sliceFlat J (Q.slice t) x ((spacelikeFlatEquiv I J g (Q.slice t) x (Q.spacelike t x)).symm ξ)
      = ξ := by
  rw [← spacelikeFlatEquiv_apply I J g (Q.slice t) x (Q.spacelike t x)]
  exact (spacelikeFlatEquiv I J g (Q.slice t) x (Q.spacelike t x)).apply_symm_apply ξ

/-- Duality is proved on all temporal-plus-spatial tangent vectors, not just on the
coordinate timelike vector. -/
theorem adaptedGradient_pair (t : ℝ) (x : S) (τ : ℝ) (ξ : SliceCovector J x)
    (a : ℝ) (w : TangentSpace J x) :
    g.form (Q.slice t x) (Q.adaptedGradient t x τ ξ)
      (a • sliceTimeVector I Q.slice t x + mfderiv J I (Q.slice t) x w) =
      τ * a + ξ w := by
  unfold adaptedGradient
  rw [Q.metric_split, Q.lower_sharp]
  field_simp [(Q.lapse_pos t x).ne']

/-- Contraction with the actual spacetime metric and its normal-slicing volume factor
is exactly the signed kinetic term plus the spatial principal term. -/
theorem weighted_gradient_pair (s t : ℝ) (x : S) (τ σ : ℝ) (ξ ζ : SliceCovector J x) :
    (Q.lapse t x * Q.relativeVolumeDensity s t x) *
      g.form (Q.slice t x) (Q.adaptedGradient t x τ ξ) (Q.adaptedGradient t x σ ζ) =
      -((Q.waveCoefficients s).mass t x * τ * σ) + (Q.waveCoefficients s).form t x ξ ζ := by
  let L := spacelikeFlatEquiv I J g (Q.slice t) x (Q.spacelike t x)
  have hf := Q.waveCoefficients_flat s t x (L.symm ξ) ζ
  rw [Q.lower_sharp t x ξ] at hf
  rw [g.symmetric (Q.slice t x) (Q.adaptedGradient t x τ ξ) (Q.adaptedGradient t x σ ζ)]
  change (Q.lapse t x * Q.relativeVolumeDensity s t x) * g.form (Q.slice t x)
    (Q.adaptedGradient t x σ ζ)
    ((-τ / Q.lapse t x ^ 2) • sliceTimeVector I Q.slice t x +
      mfderiv J I (Q.slice t) x (L.symm ξ)) = _
  rw [Q.adaptedGradient_pair, hf, Q.waveCoefficients_mass]
  field_simp [(Q.lapse_pos t x).ne']

/-- A geometric forcing per spacetime volume, expressed relative to the fixed spatial
measure and Lebesgue time. The latter is the spacetime volume when the reference spatial
measure is the reference slice volume. -/
def weightedSource (s : ℝ) (F₀ : ℝ → S → ℝ) (t : ℝ) (x : S) : ℝ :=
  (Q.lapse t x * Q.relativeVolumeDensity s t x) * F₀ t x

/-- The first variation for the product test on the genuine spacetime metric. The time
and spatial cotangent components of the test are respectively `η'φ` and `η dφ`. -/
def actionDensity (s : ℝ) (u v F₀ : ℝ → S → ℝ) (η : ℝ → ℝ) (φ : S → ℝ)
    (t : ℝ) (x : S) : ℝ :=
  (Q.lapse t x * Q.relativeVolumeDensity s t x) * g.form (Q.slice t x)
    (Q.adaptedGradient t x (v t x) (spatialD J (u t) x))
    (Q.adaptedGradient t x (deriv (fun r => η r * φ x) t) (spatialD J (fun y => η t * φ y) x))
      - η t * (Q.weightedSource s F₀ t x * φ x)

private theorem actionDensity_split (s : ℝ) (u v F₀ : ℝ → S → ℝ) (η : ℝ → ℝ)
    (φ : S → ℝ) (hη : ContDiff ℝ ∞ η) (hφ : ContMDiff J 𝓘(ℝ, ℝ) 1 φ) (t : ℝ) (x : S) :
    Q.actionDensity s u v F₀ η φ t x =
      η t * ((Q.waveCoefficients s).form t x (spatialD J (u t) x) (spatialD J φ x)
        - Q.weightedSource s F₀ t x * φ x) -
      deriv η t * ((Q.waveCoefficients s).mass t x * v t x * φ x) := by
  unfold actionDensity
  have ht := (((hη.differentiable (by simp) t).hasDerivAt).mul_const (φ x)).deriv
  have hs : spatialD J (fun y => η t * φ y) x = η t • spatialD J φ x :=
    const_smul_mfderiv (hφ.mdifferentiable (by simp) x) (η t)
  rw [ht, hs, Q.weighted_gradient_pair]
  simp only [map_smul, smul_eq_mul]
  ring

variable [MeasurableSpace S]

/-- Stationarity of the Lorentzian metric action with compact interior time tests and
compactly supported spatial factors. No coefficient equation, energy identity, or bound
is assumed. Both the variation and source are included in the action density. -/
def IsStationaryWaveOn (s : ℝ) (μ : Measure S) (T : Set ℝ) (u v F₀ : ℝ → S → ℝ) : Prop :=
  ∀ (φ : S → ℝ), ContMDiff J 𝓘(ℝ, ℝ) 1 φ → HasCompactSupport φ →
  ∀ (η : ℝ → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ T →
    Integrable (fun t => ∫ x, Q.actionDensity s u v F₀ η φ t x ∂μ) ∧
      (∫ t, ∫ x, Q.actionDensity s u v F₀ η φ t x ∂μ) = 0

variable [CompactSpace S] [BorelSpace S]

/-- The normal Lorentzian variational equation implies the divergence-form weak equation
on spacetime. Compact support is used to justify separating the kinetic, spatial and source
integrals even though field regularity is only local in time. -/
theorem spacetimeWeak_of_stationary (s : ℝ) (μ : Measure S) [IsFiniteMeasure μ]
    {T : Set ℝ} (hT : IsOpen T) {u v b F₀ : ℝ → S → ℝ}
    (hr : VariationalRegularityOn (Q.waveCoefficients s) T u v b (Q.weightedSource s F₀))
    (hw : Q.IsStationaryWaveOn s μ T u v F₀) :
    IsSpacetimeWeakWaveOn (Q.waveCoefficients s) μ T u v (Q.weightedSource s F₀) := by
  intro φ hφ hc η hη hηc hηT
  let G := Q.waveCoefficients s
  let m := fun t x => G.mass t x * v t x * φ x
  let e := fun t x => G.form t x (spatialD J (u t) x) (spatialD J φ x) -
    Q.weightedSource s F₀ t x * φ x
  let P := fun t => ∫ x, m t x ∂μ
  let B := fun t => ∫ x, e t x ∂μ
  have hφ' : ContinuousOn (fun p : ℝ × S => φ p.2) (T ×ˢ Set.univ) :=
    (hφ.continuous.comp continuous_snd).continuousOn
  have hm : ContinuousOn (Function.uncurry m) (T ×ˢ Set.univ) :=
    (hr.mass_cont.mul hr.velocity_cont).mul hφ'
  have he : ContinuousOn (Function.uncurry e) (T ×ˢ Set.univ) :=
    (hr.stress_test_cont φ hφ hc).sub (hr.source_cont.mul hφ')
  have hP : ContinuousOn P T := continuousOn_compact_spatial_integral μ hm
  have hB : ContinuousOn B T := continuousOn_compact_spatial_integral μ he
  have iP := integrable_test_product hT (hη.continuous_deriv (by simp)) hηc.deriv
    (tsupport_deriv_subset.trans hηT) hP
  have iB := integrable_test_product hT hη.continuous hηc hηT hB
  refine ⟨iP, iB, ?_⟩
  have hev (r : ℝ) : (∫ x, Q.actionDensity s u v F₀ η φ r x ∂μ) =
      η r * B r - deriv η r * P r := by
    simp_rw [Q.actionDensity_split s u v F₀ η φ hη hφ]
    change (∫ x, η r * e r x - deriv η r * m r x ∂μ) = _
    by_cases h : r ∈ T
    · have ie := (continuous_spatial_slice he h).integrable_of_hasCompactSupport
        (μ := μ) (HasCompactSupport.of_compactSpace _)
      have im := (continuous_spatial_slice hm h).integrable_of_hasCompactSupport
        (μ := μ) (HasCompactSupport.of_compactSpace _)
      rw [integral_sub (ie.const_mul _) (im.const_mul _), integral_const_mul, integral_const_mul]
    · have z : η r = 0 := image_eq_zero_of_notMem_tsupport (fun q => h (hηT q))
      have zd : deriv η r = 0 := image_eq_zero_of_notMem_tsupport
        (fun q => h (hηT (tsupport_deriv_subset q)))
      simp [z, zd]
  have hz : (∫ r, η r * B r - deriv η r * P r) = 0 := by
    calc
      _ = ∫ r, ∫ x, Q.actionDensity s u v F₀ η φ r x ∂μ :=
        integral_congr_ae (Eventually.of_forall fun r => (hev r).symm)
      _ = 0 := (hw φ hφ hc η hη hηc hηT).2
  have iB' : Integrable (fun r => η r * B r) := iB
  have iP' : Integrable (fun r => deriv η r * P r) := iP
  rw [integral_sub iB' iP'] at hz
  exact (sub_eq_zero.mp hz).symm

/-- Work-energy balance deduced directly from first variations of the shared
Lorentzian metric, for sufficiently regular scalar fields on compact spatial slices. -/
theorem stationary_wave_energy_balance [T2Space S] (s : ℝ) (μ : Measure S) [IsFiniteMeasure μ]
    {T : Set ℝ} (hT : IsOpen T) {u v b F₀ : ℝ → S → ℝ}
    (hr : VariationalRegularityOn (Q.waveCoefficients s) T u v b (Q.weightedSource s F₀))
    (hw : Q.IsStationaryWaveOn s μ T u v F₀) :
    HasWaveEnergyBalanceOn (Q.waveCoefficients s) μ T u v (Q.weightedSource s F₀) :=
  Q.spacetime_wave_energy_balance s μ hT hr (Q.spacetimeWeak_of_stationary s μ hT hr hw)

/-- Homogeneous exponential estimate directly for stationarity of the Lorentzian action. -/
theorem stationary_wave_energy_estimate [T2Space S] (s : ℝ) (μ : Measure S) [IsFiniteMeasure μ]
    {T : Set ℝ} (hT : IsOpen T) (K₀ : ℝ) {u v b : ℝ → S → ℝ}
    (hg : GrowthControlledOn (Q.waveCoefficients s) T K₀)
    (hr : VariationalRegularityOn (Q.waveCoefficients s) T u v b (fun _ _ => 0))
    (hw : Q.IsStationaryWaveOn s μ T u v (fun _ _ => 0)) :
    HasWaveEnergyEstimateOn (Q.waveCoefficients s) μ T u v K₀ := by
  have h0 : Q.weightedSource s (fun _ _ => 0) = fun _ _ => 0 := by
    funext t x
    simp [weightedSource]
  have hr' : VariationalRegularityOn (Q.waveCoefficients s) T u v b
      (Q.weightedSource s (fun _ _ => 0)) := by rw [h0]; exact hr
  have hsp := Q.spacetimeWeak_of_stationary s μ hT hr' hw
  rw [h0] at hsp
  exact compactWaveEstimateTheorem _ μ inferInstance inferInstance inferInstance inferInstance T
    hT K₀ u v b hg hr.toWaveRegularityOn (weakWaveOn_of_spacetime _ μ hT hr hsp)

attribute [local instance] tangentNormable tangentSeminorm tangentNorm tangentScalar
  cotNorm cotSpace doubleNorm doubleSpace

/-- Classical formulation: a jointly C² displacement supplies its own velocity,
acceleration, spatial differentiability and mixed time/spatial derivative. The action
hypothesis is the genuine stationary Lorentzian first variation on the slicing. -/
theorem classical_stationary_wave_energy_balance [J.Boundaryless] [T2Space S]
    (s : ℝ) (μ : Measure S) [IsFiniteMeasure μ] {T : Set ℝ} (hT : IsOpen T) (u F₀ : ℝ → S → ℝ)
    (hu : ContMDiffOn ((𝓘(ℝ, ℝ)).prod J) 𝓘(ℝ, ℝ) 2 (Function.uncurry u) (T ×ˢ univ))
    (hm : ∀ t ∈ T, ∀ x, DifferentiableAt ℝ (fun r => (Q.waveCoefficients s).mass r x) t)
    (ha : ∀ t ∈ T, ∀ x, DifferentiableAt ℝ (fun r => (Q.waveCoefficients s).form r x) t)
    (he : ContinuousOn (Function.uncurry (energyDensity (Q.waveCoefficients s) u
      (timeDerivative u))) (T ×ˢ univ))
    (hr : ContinuousOn (Function.uncurry (rawRate (Q.waveCoefficients s) u (timeDerivative u)
      (timeDerivative (timeDerivative u)))) (T ×ˢ univ))
    (hc : VariationalContinuityOn (Q.waveCoefficients s) T u (timeDerivative u)
      (timeDerivative (timeDerivative u)) (Q.weightedSource s F₀))
    (hw : Q.IsStationaryWaveOn s μ T u (timeDerivative u) F₀) :
    HasWaveEnergyBalanceOn (Q.waveCoefficients s) μ T u (timeDerivative u) (Q.weightedSource s F₀) :=
  Q.stationary_wave_energy_balance s μ hT
    { toWaveRegularityOn := waveRegularity_of_jointC2 _ hT u hu hm ha he hr
      toVariationalContinuityOn := hc } hw

end TruthMines.Core.Analysis.HyperbolicPDE.NormalSpacelikeSlices
