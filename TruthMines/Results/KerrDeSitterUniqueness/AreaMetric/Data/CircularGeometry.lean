module

public import TruthMines.Results.KerrDeSitterUniqueness.CircularAllBlockCalculus

public import TruthMines.Core.Geometry.Lorentzian.Ernst.CircularRicci
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Data.AreaGeometry

/-! # Circular spacetime metric data for the area estimates
The regularity, Levi-Civita and Einstein hypotheses refer to a genuine
four-dimensional manifold metric and its actual coordinate expression. -/
@[expose] public noncomputable section
open Bundle Set Filter
open scoped Manifold Topology ContDiff Matrix BigOperators
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.CircularAllBlock
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
local notation "I₀" => 𝓘(ℝ,SpacetimeModel)
variable {X : Type*} [TopologicalSpace X] [ChartedSpace SpacetimeModel X] [IsManifold I₀ ∞ X]

def lapseAxialGram (U V shift : OrbitPlane→ℝ) (p : OrbitPlane) : OrbitMatrix :=
  sym2 (V p^2) (-(V p^2*shift p)) (V p^2*(shift p)^2-U p^2)

def conformalBase (μ : ℝ) (a : OrbitPlane→ℝ) (x : OrbitPlane) : OrbitMatrix :=
  sym2 (μ^2*Real.exp (2*a x)) 0 (Real.exp (2*a x))

/-- Full native Einstein data at a point in an open circular chart.
The separate twist equation identifies the differential of the angular shift.
No second-order horizontal Ricci or Hessian consequence is postulated. -/
structure CircularEinsteinPoint (g : PseudoRiemannianMetric I₀ X)
    (D : CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀ : X → Type _))
    (c : OpenPartialHomeomorph X SpacetimeModel) (p : X) (Q : OrbitPlane→OrbitMatrix)
    (U V shift : OrbitPlane→ℝ) (Ω : Set OrbitPlane) (Λ : ℝ) where
  compatible : g.Compatible D
  torsion : D.torsion=0
  smooth : ∀ W : Set X, IsOpen W → ContMDiffCovariantDerivativeOn SpacetimeModel ∞ D.toFun W
  atlas : c∈IsManifold.maximalAtlas I₀ ∞ X
  regular : RegularBlocks Q (lapseAxialGram U V shift) Ω
  lapse : ContDiffOn ℝ 2 U Ω
  axial : ContDiffOn ℝ 2 V Ω
  angular : DifferentiableOn ℝ shift Ω
  nonzero : ∀ y∈Ω, U y≠0 ∧ V y≠0
  source : p∈c.source
  interior : proj (c p)∈Ω
  represents : blockMetric g c =ᶠ[𝓝 (c p)] blockRepresentative Q (lapseAxialGram U V shift)
  christoffel : ∀ a i j, DifferentiableAt ℝ
    (fun y=>orbitBlockChristoffel Q (lapseAxialGram U V shift) y a i j) (proj (c p))
  einstein : ∀ v w : TangentSpace I₀ p, CurvatureOperator.ricciTensor D smooth torsion p v w =
    Λ * g.form p v w

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
