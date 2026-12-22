module

public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Geometry.Manifold.ContMDiff.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Energy for a divergence-form wave on a spatial manifold

The spatial first derivative is the actual manifold differential. The positive density and
symmetric positive cometric are the coefficients of a zero-shift wave operator on a foliation;
no choice of spatial coordinates or second, unrelated spacetime metric enters the theorem.
Spatial tests are compactly supported. Testing all boundary values is a variational condition:
an arbitrary finite Borel measure need not detect a classical boundary flux. Integrability of
each weak term is explicit, so the Bochner integral cannot silently turn an undefined pairing
into a solution.

See M. E. Taylor, *Partial Differential Equations I*, Ch. 2, §§5, 8; J. K. Hunter,
*Notes on Partial Differential Equations*, Ch. 7.
-/

@[expose] public section
noncomputable section

open Bundle Filter MeasureTheory Set
open scoped Manifold Topology ContDiff

namespace TruthMines.Core.Analysis.HyperbolicPDE

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]

/-- The true cotangent space to the spatial slice. -/
abbrev SliceCovector (x : M) := TangentSpace I x →L[ℝ] ℝ

/-- Spatial differential of a scalar test or solution at a point of the slice. -/
def spatialD (u : M → ℝ) (x : M) : SliceCovector I x := mfderiv I 𝓘(ℝ, ℝ) u x

variable [IsManifold I ∞ M]

-- Normability of each real tangent fiber is transported by the actual tangent
-- trivialization. Only time derivatives at fixed spatial points use a compatible norm.
local instance tangentNormable (x : M) : IsNormableSpace ℝ (TangentSpace I x) :=
  ((trivializationAt E (TangentSpace I) x).continuousLinearEquivAt ℝ x
    (FiberBundle.mem_baseSet_trivializationAt' x)).isNormableSpace

local instance tangentSeminorm (x : M) : SeminormedAddCommGroup (TangentSpace I x) :=
  IsNormableSpace.toSeminormedAddCommGroup ℝ _
local instance tangentNorm (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  NormedAddCommGroup.ofSeparation fun v hv =>
    (Metric.inseparable_iff.2 (show dist v 0 = 0 by simpa using hv)).eq
local instance tangentScalar (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  IsNormableSpace.toNormedSpace ℝ _


/-- Positive kinetic density and positive symmetric contravariant principal coefficient.
Weights are relative to the spatial integration measure, not built into a new volume model. -/
structure WaveCoefficients where
  mass : ℝ → M → ℝ
  form : ℝ → (x : M) → SliceCovector I x →L[ℝ] SliceCovector I x →L[ℝ] ℝ
  mass_pos : ∀ t x, 0 < mass t x
  symm : ∀ t x a b, form t x a b = form t x b a
  pos : ∀ t x (a : SliceCovector I x), a ≠ 0 → 0 < form t x a a

variable {I} (G : WaveCoefficients I (M := M))

-- These are the existing Mathlib norm and scalar action, registered as elaboration shortcuts
-- for iterated continuous duals. No new norm, topology, metric, or connection is defined.
local instance cotNorm (x : M) : NormedAddCommGroup (SliceCovector I x) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance cotSpace (x : M) : NormedSpace ℝ (SliceCovector I x) :=
  ContinuousLinearMap.toNormedSpace
local instance doubleNorm (x : M) : NormedAddCommGroup (SliceCovector I x →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance doubleSpace (x : M) : NormedSpace ℝ (SliceCovector I x →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

/-- Time derivatives use Mathlib's derivative, not extra free coefficient data. -/
def massRate (t : ℝ) (x : M) := deriv (fun s => G.mass s x) t
def formRate (t : ℝ) (x : M) := deriv (fun s => G.form s x) t

/-- Time-slice energy density of the solution and its velocity. -/
def energyDensity (u v : ℝ → M → ℝ) (t : ℝ) (x : M) : ℝ :=
  (G.mass t x * (v t x)^2 + G.form t x (spatialD I (u t) x) (spatialD I (u t) x)) / 2

/-- Forcing work plus variation of the principal and kinetic coefficients. -/
def powerDensity (u v f : ℝ → M → ℝ) (t : ℝ) (x : M) : ℝ :=
  f t x * v t x +
    (formRate G t x (spatialD I (u t) x) (spatialD I (u t) x) -
      massRate G t x * (v t x)^2) / 2

/-- Unsimplified product-rule density before the weak PDE is tested. -/
def rawRate (u v b : ℝ → M → ℝ) (t : ℝ) (x : M) : ℝ :=
  (massRate G t x * (v t x)^2 + 2 * G.mass t x * v t x * b t x +
    formRate G t x (spatialD I (u t) x) (spatialD I (u t) x) +
    2 * G.form t x (spatialD I (u t) x) (spatialD I (v t) x)) / 2

variable [MeasurableSpace M] (μ : Measure M)

/-- Spatial integral of the actual kinetic and differential energy. -/
def waveEnergy (u v : ℝ → M → ℝ) (t : ℝ) : ℝ := ∫ x, energyDensity G u v t x ∂μ

/-- The spatial weak form of `∂t(ρ ∂t u) - div(A du) = f`, for every compactly
supported differentiable spatial test. It is not the energy balance. -/
def IsWeakWaveOn (T : Set ℝ) (u v b f : ℝ → M → ℝ) : Prop :=
  ∀ (t : ℝ), t ∈ T → ∀ (φ : M → ℝ), ContMDiff I 𝓘(ℝ, ℝ) 1 φ → HasCompactSupport φ →
    let momentum := fun x => (G.mass t x * b t x + massRate G t x * v t x) * φ x
    let spatial := fun x => G.form t x (spatialD I (u t) x) (spatialD I φ x)
    let source := fun x => f t x * φ x
    Integrable momentum μ ∧ Integrable spatial μ ∧ Integrable source μ ∧
      (∫ x, momentum x + spatial x - source x ∂μ) = 0

/-- Strong-in-time first spatial jet and ordinary continuity of the scalar contractions
on a compact time slab. No derivative or bound for the integrated energy is a hypothesis. -/
structure WaveRegularityOn (T : Set ℝ) (u v b : ℝ → M → ℝ) : Prop where
  velocity : ∀ t ∈ T, ∀ x, HasDerivAt (fun s => u s x) (v t x) t
  acceleration : ∀ t ∈ T, ∀ x, HasDerivAt (fun s => v s x) (b t x) t
  spatial_jet : ∀ t ∈ T, ∀ x, HasDerivAt (fun s => spatialD I (u s) x) (spatialD I (v t) x) t
  displacement_space : ∀ t ∈ T, ContMDiff I 𝓘(ℝ, ℝ) 1 (u t)
  velocity_space : ∀ t ∈ T, ContMDiff I 𝓘(ℝ, ℝ) 1 (v t)
  mass_time : ∀ t ∈ T, ∀ x, DifferentiableAt ℝ (fun s => G.mass s x) t
  form_time : ∀ t ∈ T, ∀ x, DifferentiableAt ℝ (fun s => G.form s x) t
  energy_cont : ContinuousOn (Function.uncurry (energyDensity G u v)) (T ×ˢ Set.univ)
  raw_cont : ContinuousOn (Function.uncurry (rawRate G u v b)) (T ×ˢ Set.univ)

/-- Exact interface: a sufficiently regular weak wave satisfies the forcing/work identity. -/
def HasWaveEnergyBalanceOn (T : Set ℝ) (u v f : ℝ → M → ℝ) : Prop :=
  ∀ t ∈ T, HasDerivAt (waveEnergy G μ u v) (∫ x, powerDensity G u v f t x ∂μ) t

/-- Geometric coefficient bounds for a homogeneous energy estimate. No wave or energy
functional occurs in these pointwise comparisons of the coefficients. -/
def GrowthControlledOn (T : Set ℝ) (K : ℝ) : Prop :=
  (∀ t ∈ T, ∀ x, -(massRate G t x) ≤ K * G.mass t x) ∧
  ∀ t ∈ T, ∀ x (a : SliceCovector I x), formRate G t x a a ≤ K * G.form t x a a

/-- The desired homogeneous exponential energy estimate, valid for any two times. -/
def HasWaveEnergyEstimateOn (T : Set ℝ) (u v : ℝ → M → ℝ) (K : ℝ) : Prop :=
  ∀ s t : ℝ, s ≤ t → Icc s t ⊆ T →
    waveEnergy G μ u v t ≤ Real.exp (K * (t-s)) * waveEnergy G μ u v s


/-- Exact initial theorem interface on a compact spatial slice, in arbitrary dimension
(in particular three). The weak equation quantifies over all spatial tests. -/
def CompactWaveEnergyTheorem : Prop :=
  CompactSpace M → T2Space M → BorelSpace M → IsFiniteMeasure μ →
    ∀ (T : Set ℝ), IsOpen T → ∀ (u v b f : ℝ → M → ℝ), WaveRegularityOn G T u v b →
      IsWeakWaveOn G μ T u v b f → HasWaveEnergyBalanceOn G μ T u v f

/-- Target estimate for time-dependent coefficients and vanishing forcing; it does not
assert existence of a solution. -/
def CompactWaveEstimateTheorem : Prop :=
  CompactSpace M → T2Space M → BorelSpace M → IsFiniteMeasure μ →
    ∀ (T : Set ℝ), IsOpen T → ∀ (K : ℝ) (u v b : ℝ → M → ℝ), GrowthControlledOn G T K →
      WaveRegularityOn G T u v b → IsWeakWaveOn G μ T u v b (fun _ _ => 0) →
      HasWaveEnergyEstimateOn G μ T u v K


omit [MeasurableSpace M] in
/-- The product rule for the kinetic term and the pulled-back cotangent energy. -/
theorem hasDerivAt_energyDensity {T : Set ℝ} {u v b : ℝ → M → ℝ}
    (h : WaveRegularityOn G T u v b) {t : ℝ} (ht : t ∈ T) (x : M) :
    HasDerivAt (fun s => energyDensity G u v s x) (rawRate G u v b t x) t := by
  let z := fun s => spatialD I (u s) x
  let z' := spatialD I (v t) x
  have hz : HasDerivAt z z' t := h.spatial_jet t ht x
  have hA : HasDerivAt (fun s => G.form s x) (formRate G t x) t :=
    (h.form_time t ht x).hasDerivAt
  have hm : HasDerivAt (fun s => G.mass s x) (massRate G t x) t :=
    (h.mass_time t ht x).hasDerivAt
  have hv := h.acceleration t ht x
  have hs := ((hA.clm_apply hz).clm_apply hz)
  have hq := (((hm.mul (hv.mul hv)).add hs).div_const 2)
  convert hq using 1
  · ext s; simp [energyDensity, z, pow_two]
  · simp only [rawRate, z, z', add_apply, Pi.mul_apply]
    rw [G.symm t x (spatialD I (v t) x) (spatialD I (u t) x)]
    ring

/-- Restriction of a jointly continuous scalar field to one time slice. -/
theorem continuous_spatial_slice {X : Type*} [TopologicalSpace X] {T : Set ℝ}
    {F : ℝ → X → ℝ} (hF : ContinuousOn (Function.uncurry F) (T ×ˢ Set.univ))
    {s : ℝ} (hs : s ∈ T) : Continuous (F s) := by
  apply continuousOn_univ.mp
  exact hF.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun x _hx => ⟨hs, mem_univ x⟩)

/-- Differentiate a compact spatial integral on an arbitrary open time domain, deriving the
local integrable majorant from continuity of the pointwise derivative on a compact time slab. -/
theorem hasDerivAt_compact_spatial_integral
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {T : Set ℝ} (hT : IsOpen T) {t : ℝ} (ht : t ∈ T)
    {F D : ℝ → X → ℝ} (hF : ContinuousOn (Function.uncurry F) (T ×ˢ Set.univ))
    (hD : ContinuousOn (Function.uncurry D) (T ×ˢ Set.univ))
    (hd : ∀ s ∈ T, ∀ x, HasDerivAt (fun r => F r x) (D s x) s) :
    HasDerivAt (fun s => ∫ x, F s x ∂μ) (∫ x, D t x ∂μ) t := by
  obtain ⟨S, hSn, hSc, hST⟩ :=
    exists_mem_nhds_isCompact_mapsTo (f := id) continuous_id (hT.mem_nhds ht)
  have hsubs : S ×ˢ (Set.univ : Set X) ⊆ T ×ˢ Set.univ :=
    fun p hp => ⟨hST hp.1, hp.2⟩
  obtain ⟨C, hC⟩ := (hSc.prod isCompact_univ).exists_bound_of_continuousOn (hD.mono hsubs)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F) (F' := D)
    (bound := fun _ => C) hSn ?_ ?_ ?_ ?_ (integrable_const C) ?_).2
  · filter_upwards [hT.mem_nhds ht] with s hs
    exact (continuous_spatial_slice hF hs).aestronglyMeasurable
  · exact (continuous_spatial_slice hF ht).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact (continuous_spatial_slice hD ht).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun x s hs => hC (s,x) ⟨hs, mem_univ x⟩
  · exact Filter.Eventually.of_forall fun x s hs => hd s (hST hs) x

/-- Power integrability is a consequence of the raw product rule and the three genuine
weak pairings evaluated at the velocity; it is not an additional regularity assumption. -/
private theorem integrable_powerDensity
    [CompactSpace M] [BorelSpace M] [IsFiniteMeasure μ] {T : Set ℝ} {u v b f : ℝ → M → ℝ}
    (hr : WaveRegularityOn G T u v b) (hw : IsWeakWaveOn G μ T u v b f) {t : ℝ} (ht : t ∈ T) :
    Integrable (powerDensity G u v f t) μ := by
  have htest := hw t ht (v t) (hr.velocity_space t ht) (HasCompactSupport.of_compactSpace _)
  have ir : Integrable (rawRate G u v b t) μ :=
    (continuous_spatial_slice hr.raw_cont ht).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  apply (ir.sub ((htest.1.add htest.2.1).sub htest.2.2.1)).congr
  refine Filter.Eventually.of_forall fun x => ?_
  change rawRate G u v b t x -
    ((G.mass t x * b t x + massRate G t x * v t x) * v t x +
      G.form t x (spatialD I (u t) x) (spatialD I (v t) x) - f t x * v t x) =
        powerDensity G u v f t x
  unfold rawRate powerDensity
  ring

/-- Exact energy/work identity for the variable-density, divergence-form scalar wave. -/
theorem compactWaveEnergyTheorem : CompactWaveEnergyTheorem G μ := by
  intro hcomp hhaus hBorel hfin T hT u v b f hreg hw t ht
  have hraw := hasDerivAt_compact_spatial_integral μ hT ht hreg.energy_cont hreg.raw_cont
    (fun _s hs x => hasDerivAt_energyDensity G hreg hs x)
  have htest := (hw t ht (v t) (hreg.velocity_space t ht) (HasCompactSupport.of_compactSpace _)).2.2.2
  have ir : Integrable (rawRate G u v b t) μ :=
    (continuous_spatial_slice hreg.raw_cont ht).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have ip := integrable_powerDensity G μ hreg hw ht
  have he : (∫ x, rawRate G u v b t x - powerDensity G u v f t x ∂μ) = 0 := by
    convert htest using 1
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by unfold rawRate powerDensity; ring
  rw [integral_sub ir ip, sub_eq_zero] at he
  change HasDerivAt (fun s => ∫ x, energyDensity G u v s x ∂μ) (∫ x, powerDensity G u v f t x ∂μ) t
  rw [← he]
  exact hraw

/-- Scalar energy comparison on a closed time interval, from Mathlib's one-sided
Grönwall inequality. The differential inequality is required only on this interval. -/
theorem energy_le_of_derivative_bound {T : Set ℝ} (W P : ℝ → ℝ) (K s t : ℝ)
    (hder : ∀ r ∈ T, HasDerivAt W (P r) r) (hle : ∀ r ∈ Icc s t, P r ≤ K * W r)
    (hst : s ≤ t) (hin : Icc s t ⊆ T) : W t ≤ Real.exp (K*(t-s))* W s := by
  have h := le_gronwallBound_of_liminf_deriv_right_le (f := W) (f' := P)
    (K := K) (ε := 0) (δ := W s)
    (fun r h => (hder r (hin h)).continuousAt.continuousWithinAt)
    (fun r h a ha => (hder r (hin (Ico_subset_Icc_self h))).hasDerivWithinAt.liminf_right_slope_le ha)
    (le_refl _) (fun r h => by simpa only [add_zero] using hle r (Ico_subset_Icc_self h))
    t (right_mem_Icc.mpr hst)
  simpa only [gronwallBound_ε0, mul_comm] using h

omit [MeasurableSpace M] in
/-- The coefficient-growth hypotheses bound the homogeneous power pointwise,
before any spatial integration or localization. -/
theorem homogeneous_power_le_energy {T : Set ℝ} {K : ℝ} (hg : GrowthControlledOn G T K)
    (u v : ℝ → M → ℝ) (r : ℝ) (hr : r ∈ T) (x : M) :
    powerDensity G u v (fun _ _ => 0) r x ≤ K * energyDensity G u v r x := by
  have hm := mul_le_mul_of_nonneg_right (hg.1 r hr x) (sq_nonneg (v r x))
  have hA := hg.2 r hr x (spatialD I (u r) x)
  simp only [powerDensity, energyDensity, zero_mul, zero_add]
  nlinarith only [hm, hA]

/-- Integrating-factor estimate for the homogeneous wave on every compact time subinterval. -/
theorem compactWaveEstimateTheorem : CompactWaveEstimateTheorem G μ := by
  intro hcomp hhaus hBorel hfin T hT K u v b hg hr hw s t hst hsub
  let W := waveEnergy G μ u v
  let P := fun r => ∫ x, powerDensity G u v (fun _ _ => 0) r x ∂μ
  have hbal : ∀ r ∈ T, HasDerivAt W (P r) r :=
    compactWaveEnergyTheorem G μ hcomp hhaus hBorel hfin T hT u v b _ hr hw
  have hp : ∀ r ∈ T, P r ≤ K * W r := by
    intro r hrT
    have ip := integrable_powerDensity G μ hr hw hrT
    have ie := (continuous_spatial_slice hr.energy_cont hrT).integrable_of_hasCompactSupport
      (μ := μ) (HasCompactSupport.of_compactSpace _)
    calc
      P r ≤ ∫ x, K * energyDensity G u v r x ∂μ := by
        apply integral_mono ip (ie.const_mul K)
        intro x
        exact homogeneous_power_le_energy G hg u v r hrT x
      _ = K * W r := integral_const_mul _ _
  exact energy_le_of_derivative_bound W P K s t hbal (fun r h => hp r (hsub h))
    hst hsub

end TruthMines.Core.Analysis.HyperbolicPDE
