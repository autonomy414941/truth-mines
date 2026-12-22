module

public import TruthMines.Core.Geometry.Lorentzian.Basic
public import TruthMines.Core.Analysis.HyperbolicPDE.SpacetimeWeak
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The scalar wave on an orthogonal spacetime slicing

The spatial metric is pulled back from the shared Lorentzian metric by the genuine
differential of the slice. Spacelikeness makes this lowering map a continuous linear
equivalence. The lapse is read from the squared speed of the temporal coordinate curve;
the relative spatial density is the square root of the absolute determinant of the
reference-inverse/current spatial metric. The weighted inverse metric realizes the actual
principal coefficient of the normal-slicing divergence form.

The reference integration measure is an explicit input. Identifying it with a geometric
volume measure, and deriving the covariant second-order operator in charts, are distinct
from this normal-slicing variational energy statement.
-/

@[expose] public section
noncomputable section
open Bundle
open scoped Manifold ContDiff
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Core.Analysis.HyperbolicPDE
variable {E H M F K S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K] (J : ModelWithCorners ℝ F K)
  [TopologicalSpace S] [ChartedSpace K S] [IsManifold J ∞ S]

/-- The musical isomorphism for the metric induced on a spacelike slice. Positivity proves
injectivity; finite dimension proves surjectivity, yielding the continuous inverse. -/
def spacelikeFlatEquiv [FiniteDimensional ℝ F]
    (g : LorentzianMetric I M) (ι : S → M) (x : S)
    (hpos : ∀ w : TangentSpace J x, w ≠ 0 → 0 < g.sliceFlat J ι x w w) :
    TangentSpace J x ≃L[ℝ] (TangentSpace J x →L[ℝ] ℝ) := by
  let chart := (trivializationAt F (TangentSpace J) x).continuousLinearEquivAt ℝ x
    (FiberBundle.mem_baseSet_trivializationAt' x)
  letI : FiniteDimensional ℝ (TangentSpace J x) := chart.symm.toLinearEquiv.finiteDimensional
  let L : TangentSpace J x →ₗ[ℝ] Module.Dual ℝ (TangentSpace J x) :=
    { toFun := fun w => (g.sliceFlat J ι x w).toLinearMap
      map_add' := fun a b => by ext z; simp [LorentzianMetric.sliceFlat]
      map_smul' := fun c a => by ext z; simp [LorentzianMetric.sliceFlat] }
  have hi : Function.Injective L := by
    intro u v huv
    by_contra h
    have he : L (u-v) = 0 := by rw [map_sub, huv, sub_self]
    have he' := congrArg (fun a : Module.Dual ℝ (TangentSpace J x) => a (u-v)) he
    exact (ne_of_gt (hpos _ (sub_ne_zero.mpr h))) he'
  let e := L.linearEquivOfInjective hi Subspace.dual_finrank_eq.symm
  let dualEq : Module.Dual ℝ (TangentSpace J x) ≃ₗ[ℝ] (TangentSpace J x →L[ℝ] ℝ) :=
    LinearMap.toContinuousLinearMap
  exact (e.trans dualEq).toContinuousLinearEquiv

theorem spacelikeFlatEquiv_apply [FiniteDimensional ℝ F]
    (g : LorentzianMetric I M) (ι : S → M) (x : S) (hpos)
    (w : TangentSpace J x) : spacelikeFlatEquiv I J g ι x hpos w = g.sliceFlat J ι x w := by
  ext z
  rfl


/-- The inverse spatial metric, multiplied by the lapse and by its density relative to
the fixed spatial reference measure. No inverse metric is supplied as data. -/
def normalWaveCoefficients [FiniteDimensional ℝ F]
    (g : LorentzianMetric I M) (ι : ℝ → S → M) (N ν : ℝ → S → ℝ)
    (hN : ∀ t x, 0 < N t x) (hν : ∀ t x, 0 < ν t x)
    (hspace : ∀ t (x : S) (w : TangentSpace J x), w ≠ 0 → 0 < g.sliceFlat J (ι t) x w w) :
    WaveCoefficients J (M := S) := by
  let L := fun t x => spacelikeFlatEquiv I J g (ι t) x (hspace t x)
  let evaluate (x : S) : TangentSpace J x →L[ℝ] (SliceCovector J x →L[ℝ] ℝ) := by
    let chart := (trivializationAt F (TangentSpace J) x).continuousLinearEquivAt ℝ x
      (FiberBundle.mem_baseSet_trivializationAt' x)
    letI : IsNormableSpace ℝ (TangentSpace J x) := chart.isNormableSpace
    exact ContinuousLinearMap.apply ℝ ℝ
  refine { mass := fun t x => ν t x / N t x
           form := fun t x => (N t x * ν t x) •
             ((evaluate x).comp (L t x).symm.toContinuousLinearMap)
           mass_pos := fun t x => div_pos (hν t x) (hN t x)
           symm := ?_
           pos := ?_ }
  · intro t x a b
    obtain ⟨u, rfl⟩ := (L t x).surjective a
    obtain ⟨v, rfl⟩ := (L t x).surjective b
    change (N t x * ν t x) * ((L t x) v) ((L t x).symm ((L t x) u)) =
      (N t x * ν t x) * ((L t x) u) ((L t x).symm ((L t x) v))
    rw [(L t x).symm_apply_apply, (L t x).symm_apply_apply]
    exact congrArg ((N t x * ν t x) * ·) (g.symmetric (ι t x) _ _)
  · intro t x a ha
    obtain ⟨u, rfl⟩ := (L t x).surjective a
    have hu : u ≠ 0 := fun h => ha (by simp [h])
    change 0 < (N t x * ν t x) * ((L t x) u) ((L t x).symm ((L t x) u))
    rw [(L t x).symm_apply_apply]
    exact mul_pos (mul_pos (hN t x) (hν t x)) (hspace t x u hu)

/-- The coefficient built from the spacelike metric inverts its actual pullback. -/
theorem normalWaveCoefficients_flat [FiniteDimensional ℝ F]
    (g : LorentzianMetric I M) (ι : ℝ → S → M) (N ν : ℝ → S → ℝ) (hN hν hspace)
    (t : ℝ) (x : S) (w : TangentSpace J x) (ξ : SliceCovector J x) :
    (normalWaveCoefficients I J g ι N ν hN hν hspace).form t x (g.sliceFlat J (ι t) x w) ξ =
      (N t x * ν t x) * ξ w := by
  let L := spacelikeFlatEquiv I J g (ι t) x (hspace t x)
  change (N t x * ν t x) * ξ (L.symm (g.sliceFlat J (ι t) x w)) = _
  rw [← spacelikeFlatEquiv_apply I J g (ι t) x (hspace t x) w]
  change (N t x * ν t x) * ξ (L.symm (L w)) = _
  rw [L.symm_apply_apply]

/-- Velocity of the spacetime curve obtained by fixing the spatial coordinate. -/
def sliceTimeVector (ι : ℝ → S → M) (t : ℝ) (x : S) : TangentSpace I (ι t x) :=
  mfderiv 𝓘(ℝ, ℝ) I (fun s => ι s x) t ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1)

/-- Smooth orthogonal spacelike slices covering an open spacetime domain. The timelike and
spacelike inequalities refer to the same Lorentzian metric and actual manifold derivatives. -/
structure NormalSpacelikeSlices (g : LorentzianMetric I M) where
  slice : ℝ → S → M
  smooth : ContMDiff ((𝓘(ℝ, ℝ)).prod J) I ∞ (Function.uncurry slice)
  open_embedding : Topology.IsOpenEmbedding (Function.uncurry slice)
  timelike : ∀ t x, g.form (slice t x) (sliceTimeVector I slice t x) (sliceTimeVector I slice t x) < 0
  spacelike : ∀ t (x : S) (w : TangentSpace J x), w ≠ 0 → 0 < g.sliceFlat J (slice t) x w w
  orthogonal : ∀ t (x : S) (w : TangentSpace J x),
    g.form (slice t x) (sliceTimeVector I slice t x) (mfderiv J I (slice t) x w) = 0

namespace NormalSpacelikeSlices

variable {I J} {g : LorentzianMetric I M} (Q : NormalSpacelikeSlices I J (S := S) g)

/-- In zero shift the lapse is the proper-time speed of the normal coordinate curves. -/
def lapse (t : ℝ) (x : S) :=
  Real.sqrt (-(g.form (Q.slice t x) (sliceTimeVector I Q.slice t x) (sliceTimeVector I Q.slice t x)))

omit [IsManifold J ∞ S] in
theorem lapse_pos (t : ℝ) (x : S) : 0 < Q.lapse t x :=
  Real.sqrt_pos.2 (neg_pos.mpr (Q.timelike t x))

omit [IsManifold J ∞ S] in
theorem lapse_sq (t : ℝ) (x : S) : Q.lapse t x ^ 2 =
    -(g.form (Q.slice t x) (sliceTimeVector I Q.slice t x) (sliceTimeVector I Q.slice t x)) :=
  Real.sq_sqrt (neg_nonneg.mpr (Q.timelike t x).le)

omit [IsManifold J ∞ S] in
/-- The actual spacetime metric splits into the negative lapse square and the induced spatial
metric on temporal-plus-tangential vectors; the two cross terms vanish by normality. -/
theorem metric_split (t : ℝ) (x : S) (a b : ℝ) (u v : TangentSpace J x) :
    g.form (Q.slice t x)
      (a • sliceTimeVector I Q.slice t x + mfderiv J I (Q.slice t) x u)
      (b • sliceTimeVector I Q.slice t x + mfderiv J I (Q.slice t) x v) =
        -(a*b) * (Q.lapse t x)^2 + g.sliceFlat J (Q.slice t) x u v := by
  let W := sliceTimeVector I Q.slice t x
  let D := mfderiv J I (Q.slice t) x
  have h₁ : g.form (Q.slice t x) W (D v) = 0 := Q.orthogonal t x v
  have h₂ : g.form (Q.slice t x) (D u) W = 0 :=
    (g.symmetric (Q.slice t x) (D u) W).trans (Q.orthogonal t x u)
  have htt : g.form (Q.slice t x) W W = -(Q.lapse t x)^2 := by
    rw [Q.lapse_sq]; simp [W]
  change g.form (Q.slice t x) (a • W + D u) (b • W + D v) =
    -(a*b) * (Q.lapse t x)^2 + g.form (Q.slice t x) (D u) (D v)
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, h₁, h₂, htt]
  ring

variable [FiniteDimensional ℝ F]

/-- Spatial volume density relative to the reference slice. The determinant is that of
the true linear automorphism h_ref⁻¹ h_t; absolute value makes the definition orientation-free. -/
def relativeVolumeDensity (s t : ℝ) (x : S) : ℝ :=
  let current := spacelikeFlatEquiv I J g (Q.slice t) x (Q.spacelike t x)
  let ref := spacelikeFlatEquiv I J g (Q.slice s) x (Q.spacelike s x)
  Real.sqrt |((LinearEquiv.det (current.trans ref.symm).toLinearEquiv : ℝˣ) : ℝ)|

theorem relativeVolumeDensity_pos (s t : ℝ) (x : S) : 0 < Q.relativeVolumeDensity s t x := by
  unfold relativeVolumeDensity
  exact Real.sqrt_pos.2 (abs_pos.mpr (Units.ne_zero _))

/-- Matrix of the metric that the spacetime induces on a slice, in any spatial basis. -/
def sliceGramMatrix {ι : Type*} (r : ℝ) (x : S) (b : Module.Basis ι ℝ (TangentSpace J x)) :
    Matrix ι ι ℝ := fun i j => g.sliceFlat J (Q.slice r) x (b i) (b j)

/-- The intrinsic relative volume density is exactly the classical ratio of Gram
determinants in every frame, without an orientation or an orthonormality assumption. -/
theorem relativeVolumeDensity_sq_mul_det_gram {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s t : ℝ) (x : S) (b : Module.Basis ι ℝ (TangentSpace J x)) :
    Q.relativeVolumeDensity s t x ^ 2 * |(Q.sliceGramMatrix s x b).det| =
      |(Q.sliceGramMatrix t x b).det| := by
  let chart := (trivializationAt F (TangentSpace J) x).continuousLinearEquivAt ℝ x
    (FiberBundle.mem_baseSet_trivializationAt' x)
  let : FiniteDimensional ℝ (TangentSpace J x) := chart.symm.toLinearEquiv.finiteDimensional
  let A (r : ℝ) := spacelikeFlatEquiv I J g (Q.slice r) x (Q.spacelike r x)
  let forget : (TangentSpace J x →L[ℝ] ℝ) ≃ₗ[ℝ] Module.Dual ℝ (TangentSpace J x) :=
    LinearMap.toContinuousLinearMap.symm
  let L (r : ℝ) := forget.toLinearMap.comp (A r).toLinearEquiv.toLinearMap
  let P := ((A t).trans (A s).symm).toLinearEquiv
  have he : (L s).comp P.toLinearMap = L t := by
    ext w z
    change ((A s) ((A s).symm ((A t) w))) z = ((A t) w) z
    rw [(A s).apply_symm_apply]
  have heM := congrArg (LinearMap.toMatrix b b.dualBasis) he
  rw [LinearMap.toMatrix_comp b b b.dualBasis] at heM
  have hd := congrArg Matrix.det heM
  rw [Matrix.det_mul, LinearMap.det_toMatrix] at hd
  have hgram (r : ℝ) : LinearMap.toMatrix b b.dualBasis (L r) = Q.sliceGramMatrix r x b := by
    ext i j
    rw [LinearMap.toMatrix_apply, b.dualBasis_repr]
    change (spacelikeFlatEquiv I J g (Q.slice r) x (Q.spacelike r x) (b j)) (b i) = _
    rw [spacelikeFlatEquiv_apply]
    exact g.symmetric (Q.slice r x) _ _
  rw [hgram s, hgram t] at hd
  have hsq : Q.relativeVolumeDensity s t x ^ 2 = |LinearMap.det P.toLinearMap| := by
    change Real.sqrt |((LinearEquiv.det P : ℝˣ) : ℝ)| ^ 2 = _
    rw [LinearEquiv.coe_det, Real.sq_sqrt (abs_nonneg _)]
  rw [hsq, mul_comm, ← abs_mul, hd]

/-- Actual normal-slicing divergence-form wave coefficients. Both lapse and relative density
are computed from the metric, rather than supplied as unrestricted coefficient assumptions. -/
def waveCoefficients (s : ℝ) : WaveCoefficients J (M := S) :=
  normalWaveCoefficients I J g Q.slice Q.lapse (Q.relativeVolumeDensity s) Q.lapse_pos
    (Q.relativeVolumeDensity_pos s) Q.spacelike

theorem waveCoefficients_mass (s t : ℝ) (x : S) :
    (Q.waveCoefficients s).mass t x = Q.relativeVolumeDensity s t x / Q.lapse t x := rfl

theorem waveCoefficients_flat (s t : ℝ) (x : S) (w : TangentSpace J x) (ξ : SliceCovector J x) :
    (Q.waveCoefficients s).form t x (g.sliceFlat J (Q.slice t) x w) ξ =
      (Q.lapse t x * Q.relativeVolumeDensity s t x) * ξ w :=
  normalWaveCoefficients_flat I J g Q.slice Q.lapse (Q.relativeVolumeDensity s)
    Q.lapse_pos (Q.relativeVolumeDensity_pos s) Q.spacelike t x w ξ

variable [MeasurableSpace S]

/-- Specialization of the proved wave-energy law to the actual normal spacetime coefficients. -/
theorem wave_energy_balance (s : ℝ) (μ : MeasureTheory.Measure S) :
    CompactWaveEnergyTheorem (Q.waveCoefficients s) μ :=
  compactWaveEnergyTheorem _ _

theorem wave_energy_estimate (s : ℝ) (μ : MeasureTheory.Measure S) :
    CompactWaveEstimateTheorem (Q.waveCoefficients s) μ :=
  compactWaveEstimateTheorem _ _

/-- The same normal-spacetime energy balance follows from spacetime variations against
compact products, without any assumption about a tested PDE on every individual slice. -/
theorem spacetime_wave_energy_balance (s : ℝ) (μ : MeasureTheory.Measure S)
    [MeasureTheory.IsFiniteMeasure μ] [CompactSpace S] [T2Space S] [BorelSpace S]
    {T : Set ℝ} (hT : IsOpen T) {u v b f : ℝ → S → ℝ}
    (hr : VariationalRegularityOn (Q.waveCoefficients s) T u v b f)
    (hw : IsSpacetimeWeakWaveOn (Q.waveCoefficients s) μ T u v f) :
    HasWaveEnergyBalanceOn (Q.waveCoefficients s) μ T u v f :=
  spacetimeWaveEnergyBalance _ _ hT hr hw

end NormalSpacelikeSlices

end TruthMines.Core.Analysis.HyperbolicPDE
