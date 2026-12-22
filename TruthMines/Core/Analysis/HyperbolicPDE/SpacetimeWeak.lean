module

public import TruthMines.Core.Analysis.HyperbolicPDE.WaveEnergy
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # From spacetime tests to the wave energy balance -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Topology ContDiff Manifold
namespace TruthMines.Core.Analysis.HyperbolicPDE
/-- A continuous field on the open time domain remains integrable after multiplication
by a compact test supported in that domain. -/
theorem integrable_test_product {T : Set ℝ} (hT : IsOpen T) {η F : ℝ → ℝ}
    (hη : Continuous η) (hc : HasCompactSupport η) (hs : tsupport η ⊆ T)
    (hF : ContinuousOn F T) : Integrable (η * F) := by
  apply Continuous.integrable_of_hasCompactSupport _ hc.mul_right
  rw [continuous_iff_continuousAt]
  intro t
  by_cases ht : t ∈ tsupport η
  · exact hη.continuousAt.mul ((hF t (hs ht)).continuousAt (hT.mem_nhds (hs ht)))
  · have he : η =ᶠ[𝓝 t] 0 := notMem_tsupport_iff_eventuallyEq.mp ht
    have he' : η * F =ᶠ[𝓝 t] 0 := he.mono fun s h => by simp [h]
    exact (continuousAt_congr he').2 continuousAt_const

/-- A distributional time derivative against genuinely compact smooth tests recovers the pointwise
momentum equation where the input functions are continuous and the momentum is differentiable. -/
private theorem eqOn_of_weak_momentum {T : Set ℝ} (hT : IsOpen T) {P D B : ℝ → ℝ}
    (hP : ∀ t ∈ T, HasDerivAt P (D t) t) (hD : ContinuousOn D T) (hB : ContinuousOn B T)
    (weak : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ T →
      (∫ t, deriv η t * P t) = ∫ t, η t * B t) :
    EqOn (fun t => D t + B t) (fun _ => 0) T := by
  have hPc : ContinuousOn P T := fun t ht => (hP t ht).continuousAt.continuousWithinAt
  have hr : ContinuousOn (fun t => D t + B t) T := hD.add hB
  have ha : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ T → D t + B t = 0 := by
    apply hT.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hr.locallyIntegrableOn hT.measurableSet)
    intro η hη hc hs
    have idP := integrable_test_product hT (hη.continuous_deriv (by simp)) hc.deriv
      (tsupport_deriv_subset.trans hs) hPc
    have iD := integrable_test_product hT hη.continuous hc hs hD
    have iB := integrable_test_product hT hη.continuous hc hs hB
    have iP := integrable_test_product hT hη.continuous hc hs hPc
    have ibp := integral_mul_deriv_eq_deriv_mul_of_integrable (u := P) (v := η)
      (u' := D) (v' := deriv η) (fun t ht => hP t (hs ht))
      (fun t _ => (hη.differentiable (by simp) t).hasDerivAt)
      (by simpa only [mul_comm] using idP) (by simpa only [mul_comm] using iD)
      (by simpa only [mul_comm] using iP)
    have hh := weak η hη hc hs
    have ibp' : (∫ t, deriv η t * P t) = -(∫ t, η t * D t) := by
      simpa only [mul_comm] using ibp
    calc
      (∫ t, η t • (D t + B t)) = ∫ t, η t * D t + η t * B t := by
        apply integral_congr_ae
        exact Eventually.of_forall fun t => by simp [smul_eq_mul, mul_add]
      _ = (∫ t, η t * D t) + ∫ t, η t * B t := integral_add iD iB
      _ = 0 := by linarith
  have hae : (fun t => D t + B t) =ᵐ[(volume : Measure ℝ).restrict T] fun _ => 0 :=
    (ae_restrict_iff' hT.measurableSet).2 ha
  exact MeasureTheory.Measure.eqOn_open_of_ae_eq hae hT hr continuousOn_const
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (G : WaveCoefficients I (M := M)) [MeasurableSpace M] (μ : Measure M)

/-- Time-tested, variational divergence-form wave equation. Smooth time tests are compactly
supported inside the time domain and the spatial factor is any compactly supported C¹ function.
These are genuine separable spacetime tests, not the velocity or an energy identity. -/
def IsSpacetimeWeakWaveOn (T : Set ℝ) (u v f : ℝ → M → ℝ) : Prop :=
  ∀ φ : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) 1 φ → HasCompactSupport φ →
  ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ T →
    let momentum := fun t => ∫ x, G.mass t x * v t x * φ x ∂μ
    let spatial := fun t => ∫ x,
      G.form t x (spatialD I (u t) x) (spatialD I φ x) - f t x * φ x ∂μ
    Integrable (fun t => deriv η t * momentum t) ∧ Integrable (fun t => η t * spatial t) ∧
      (∫ t, deriv η t * momentum t) = ∫ t, η t * spatial t

/-- Regularity of the primitive coefficient and solution contractions for passing from a
spacetime test to a spatial slice. No tested PDE, integrated derivative or energy bound is a field. -/
structure VariationalContinuityOn (T : Set ℝ) (u v b f : ℝ → M → ℝ) : Prop where
  mass_cont : ContinuousOn (Function.uncurry G.mass) (T ×ˢ Set.univ)
  massRate_cont : ContinuousOn (Function.uncurry (massRate G)) (T ×ˢ Set.univ)
  velocity_cont : ContinuousOn (Function.uncurry v) (T ×ˢ Set.univ)
  acceleration_cont : ContinuousOn (Function.uncurry b) (T ×ˢ Set.univ)
  source_cont : ContinuousOn (Function.uncurry f) (T ×ˢ Set.univ)
  stress_test_cont : ∀ (φ : M → ℝ), ContMDiff I 𝓘(ℝ, ℝ) 1 φ → HasCompactSupport φ →
    ContinuousOn (fun p : ℝ × M =>
      G.form p.1 p.2 (spatialD I (u p.1) p.2) (spatialD I φ p.2)) (T ×ˢ Set.univ)

/-- Kinematic wave regularity and continuity of primitive variational contractions.
The latter is separate so classical solutions can supply the former from joint C². -/
structure VariationalRegularityOn (T : Set ℝ) (u v b f : ℝ → M → ℝ) : Prop
    extends WaveRegularityOn G T u v b, VariationalContinuityOn G T u v b f

/-- A jointly continuous scalar integrand on a compact finite-measure slice gives a
continuous spatial integral on the parameter domain. -/
theorem continuousOn_compact_spatial_integral {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [CompactSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {T : Set ℝ} {F : ℝ → X → ℝ} (hF : ContinuousOn (Function.uncurry F) (T ×ˢ Set.univ)) :
    ContinuousOn (fun t => ∫ x, F t x ∂μ) T :=
  continuousOn_integral_of_compact_support (μ := μ) isCompact_univ hF
    (fun _ x _ hx => (hx (mem_univ x)).elim)

variable [CompactSpace M] [BorelSpace M] [IsFiniteMeasure μ]

/-- The separated spacetime weak equation implies the spatial weak equation at *every*
interior time for sufficiently regular waves. The temporal step uses compact smooth tests,
integration by parts, and the fundamental lemma for distributions on an open set. -/
theorem weakWaveOn_of_spacetime {T : Set ℝ} (hT : IsOpen T) {u v b f : ℝ → M → ℝ}
    (hr : VariationalRegularityOn G T u v b f) (hw : IsSpacetimeWeakWaveOn G μ T u v f) :
    IsWeakWaveOn G μ T u v b f := by
  intro t ht φ hφ hc
  let m := fun r x => G.mass r x * v r x * φ x
  let d := fun r x => (G.mass r x * b r x + massRate G r x * v r x) * φ x
  let a := fun r x => G.form r x (spatialD I (u r) x) (spatialD I φ x)
  let k := fun r x => f r x * φ x
  have hφ' : ContinuousOn (fun p : ℝ × M => φ p.2) (T ×ˢ Set.univ) :=
    (hφ.continuous.comp continuous_snd).continuousOn
  have hm : ContinuousOn (Function.uncurry m) (T ×ˢ Set.univ) :=
    (hr.mass_cont.mul hr.velocity_cont).mul hφ'
  have hd : ContinuousOn (Function.uncurry d) (T ×ˢ Set.univ) :=
    ((hr.mass_cont.mul hr.acceleration_cont).add (hr.massRate_cont.mul hr.velocity_cont)).mul hφ'
  have ha : ContinuousOn (Function.uncurry a) (T ×ˢ Set.univ) := hr.stress_test_cont φ hφ hc
  have hk : ContinuousOn (Function.uncurry k) (T ×ˢ Set.univ) := hr.source_cont.mul hφ'
  let P := fun r => ∫ x, m r x ∂μ
  let D := fun r => ∫ x, d r x ∂μ
  let B := fun r => ∫ x, a r x - k r x ∂μ
  have hP (r : ℝ) (hrT : r ∈ T) : HasDerivAt P (D r) r := by
    apply hasDerivAt_compact_spatial_integral μ hT hrT hm hd
    intro y hy x
    have hh := (((hr.mass_time y hy x).hasDerivAt).mul (hr.acceleration y hy x)).mul_const (φ x)
    convert hh using 1
    dsimp [d, massRate]
    ring
  have hD : ContinuousOn D T := continuousOn_compact_spatial_integral μ hd
  have hB : ContinuousOn B T :=
    continuousOn_compact_spatial_integral μ (F := fun r x => a r x - k r x) (ha.sub hk)
  have q := eqOn_of_weak_momentum hT hP hD hB
    (fun η hη hηc hηs => (hw φ hφ hc η hη hηc hηs).2.2)
  have ID := (continuous_spatial_slice hd ht).integrable_of_hasCompactSupport
    (μ := μ) (HasCompactSupport.of_compactSpace _)
  have IA := (continuous_spatial_slice ha ht).integrable_of_hasCompactSupport
    (μ := μ) (HasCompactSupport.of_compactSpace _)
  have IK := (continuous_spatial_slice hk ht).integrable_of_hasCompactSupport
    (μ := μ) (HasCompactSupport.of_compactSpace _)
  refine ⟨ID, IA, IK, ?_⟩
  change (∫ x, d t x + a t x - k t x ∂μ) = 0
  calc
    (∫ x, d t x + a t x - k t x ∂μ) = ∫ x, d t x + (a t x - k t x) ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by ring
    _ = D t + B t := integral_add ID (IA.sub IK)
    _ = 0 := q ht

variable [T2Space M]

/-- Energy/work balance for the spacetime weak equation, rather than assuming at the
outset an equation on every time slice. -/
theorem spacetimeWaveEnergyBalance {T : Set ℝ} (hT : IsOpen T) {u v b f : ℝ → M → ℝ}
    (hr : VariationalRegularityOn G T u v b f) (hw : IsSpacetimeWeakWaveOn G μ T u v f) :
    HasWaveEnergyBalanceOn G μ T u v f :=
  compactWaveEnergyTheorem G μ inferInstance inferInstance inferInstance inferInstance T hT
    u v b f hr.toWaveRegularityOn (weakWaveOn_of_spacetime G μ hT hr hw)

end TruthMines.Core.Analysis.HyperbolicPDE
