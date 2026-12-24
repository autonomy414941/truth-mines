module

public import TruthMines.Core.Geometry.Lorentzian.CausalRelations.Basic
public import TruthMines.Core.Geometry.Lorentzian.GeodesicExponential.GaussLemma
public import Mathlib.Analysis.Convex.Star

/-! # Relative causal relations and genuine normal charts

Relative relations use exactly the native piecewise smooth relations, with
each actual curve piece required to stay inside the prescribed region.
A normal chart packages the actual compatible torsion-free connection and
its geodesics and the open star-shaped tangent domain. The intrinsic
Gauss identity is derived from these fields, not assumed.
-/

@[expose] public noncomputable section
open Set Bundle
open scoped Manifold ContDiff Topology
namespace TruthMines.Core.Geometry.Lorentzian
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

section Relative
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {G : LorentzianMetric I M}

namespace TimeOrientation

variable (T : TimeOrientation G)

/-- The native timelike piece relation, with the whole curve in a region. -/
def TimelikePieceWithin (U : Set M) (p q : M) : Prop :=
  ∃ c : SmoothCurvePiece I p q, c.IsFutureTimelike T ∧ MapsTo c.curve (Icc c.start c.finish) U

/-- The native causal piece relation, with the whole curve in a region. -/
def CausalPieceWithin (U : Set M) (p q : M) : Prop :=
  ∃ c : SmoothCurvePiece I p q, c.IsFutureCausal T ∧ MapsTo c.curve (Icc c.start c.finish) U

/-- Chronology in a region is the same finite concatenation, with every
piece contained in the region. -/
def ChronologicalWithin (U : Set M) (p q : M) : Prop :=
  Relation.TransGen (T.TimelikePieceWithin U) p q

/-- Causal precedence in a region includes the trivial path at each point
of that region, and all finite causal concatenations within it. -/
def CausalWithin (U : Set M) (p q : M) : Prop :=
  p ∈ U ∧ Relation.ReflTransGen (T.CausalPieceWithin U) p q

/-- Relative horismos is causal precedence without strict chronology. -/
def HorismosWithin (U : Set M) (p q : M) : Prop :=
  T.CausalWithin U p q ∧ ¬ T.ChronologicalWithin U p q

end TimeOrientation
end Relative

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Conn" => CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _)

namespace GeodesicExponential

/-- A genuine normal exponential chart at a point, with its actual geodesics
and star-shaped source. Neither the Gauss identity nor a causal property
of the chart is assumed. -/
structure NormalChartAt (G : LorentzianMetric I₀ M) (p : M) where
  connection : Conn
  compatible : G.toPseudoRiemannianMetric.Compatible connection
  torsion_free : connection.torsion = 0
  exp : OpenPartialHomeomorph E M
  atlas : exp.symm ∈ IsManifold.maximalAtlas I₀ ∞ M
  zero_source : (0:E) ∈ exp.source
  star_source : StarConvex ℝ (0:E) exp.source
  exp_zero : exp 0 = p
  derivative_zero : mfderiv I₀ I₀ (exp : E → M) 0 = ContinuousLinearMap.id ℝ E
  radial_geodesic : ∀ v ∈ exp.source, ∃ a b : ℝ, a < 0 ∧ 1 < b ∧
    ∃ γ : ℝ → M, IsGeodesicOn connection γ (Ioo a b) ∧
      γ 0 = p ∧ (curveVelocity (I := I₀) γ 0 : E) = v ∧ γ 1 = exp v ∧
      ∀ t ∈ Icc (0:ℝ) 1, γ t = exp (t • v)

/-- The intrinsic Gauss identity is a theorem of every such genuine normal
chart, obtained from its affine geodesics and compatible torsion-free
connection on the open star-shaped domain. -/
theorem NormalChartAt.gauss {G : LorentzianMetric I₀ M} {p : M}
    (N : NormalChartAt G p) (v : E) (hv : v ∈ N.exp.source) (a : ℝ) (w : E) :
    G.form (N.exp v) (mfderiv I₀ I₀ (N.exp : E → M) v (a • v))
      (mfderiv I₀ I₀ (N.exp : E → M) v w) = G.form p (a • v) w :=
  (intrinsic_gauss_of_radial_chart G.toPseudoRiemannianMetric p N.connection N.compatible
    N.torsion_free N.exp N.atlas N.zero_source N.star_source N.exp_zero N.derivative_zero
    N.radial_geodesic).1 v hv a w

/-- Normal charts with real affine geodesics exist on every smooth
finite-dimensional Lorentzian manifold, by the native Gauss lemma. -/
theorem exists_normalChartAt (G : LorentzianMetric I₀ M) (p : M) :
    Nonempty (NormalChartAt G p) := by
  obtain ⟨D,exp,r,met,tor,_,rp,src,ez,sm,smi,der,rad,_,_,_⟩ :=
    intrinsic_gauss_lemma G.toPseudoRiemannianMetric p
  have z : (0:E) ∈ exp.source := src ▸ Metric.mem_ball_self rp
  refine ⟨⟨D,met,tor,exp,OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn exp.symm smi sm,
    z,?_,ez,der,?_⟩⟩
  · rw [src]
    exact (convex_ball (0:E) r).starConvex (Metric.mem_ball_self rp)
  · intro v hv
    obtain ⟨γ,h,base,vel,end_,eq⟩ := rad v hv
    exact ⟨-2,2,by norm_num,by norm_num,γ,h,base,vel,end_,
      fun t ht => eq t ⟨by linarith [ht.1],ht.2⟩⟩

end GeodesicExponential
end TruthMines.Core.Geometry.Lorentzian
