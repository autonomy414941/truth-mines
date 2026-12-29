module

public import TruthMines.Results.VacuumSimilarityRigidity.Statement.Region
public import TruthMines.Core.Analysis.CompactTests
public import TruthMines.Core.Geometry.Lorentzian.CoordinateCalculus
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-! # No nonflat strong connection tangent in a slowly varying vacuum interior -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence
namespace TruthMines.Results.VacuumSimilarityRigidity
local notation "I₄" => 𝓘(ℝ, V)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold I₄ ∞ M]
local notation "Fld" => PseudoRiemannianMetric.TangentField I₄ M
local notation "Conn" => CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _)

open TruthMines.Core.Analysis

/-- Indexed as Γ^a_{i b}. We use Lebesgue measure on the fixed coordinate
ball both for the strong limit and the distributional equation. -/
abbrev Symbols := Fin 4 → Fin 4 → Fin 4 → V → ℝ

/-- Components of the actual chart connection. A constant change of
length units leaves this connection unchanged. -/
def coefficients (D : Conn) (e : OpenPartialHomeomorph M V) : Symbols :=
  fun a i b y => AtlasChart.connectionSymbol axes e D (e.symm y) (axes b) (axes i) a

/-- Strong L² convergence. No convergence of derivatives of Γ, weak
compactness of a curvature measure, or field equation for the limit. -/
def StrongLimit (Γ : ℕ → Symbols) (A : Symbols) : Prop :=
  ∀ a i b, MemLp (A a i b) 2 (volume.restrict patch) ∧
    Tendsto (fun n => ∫ y in patch, (Γ n a i b y - A a i b y) ^ 2)
      atTop (𝓝 0)

/-- An open ball for the maximum of the 64 component L² distances.
We only apply this with both arrays square-integrable on the closed ball. -/
def Near (B A : Symbols) (ε : ℝ) : Prop :=
  ∀ a i b, (∫ y in patch, (B a i b y - A a i b y) ^ 2) < ε ^ 2

/-- The curvature tested against compactly supported real C¹ functions.
Both terms of the commutator are retained. -/
def weakCurvature (A : Symbols) (a b i j : Fin 4) (ψ : V → ℝ) : ℝ :=
  (∫ y in patch, A a i b y * fderiv ℝ ψ y (axes j)) -
  (∫ y in patch, A a j b y * fderiv ℝ ψ y (axes i)) +
  ∑ m : Fin 4,
    ((∫ y in patch, A m j b y * A a i m y * ψ y) -
      (∫ y in patch, A m i b y * A a j m y * ψ y))

/-- Distributional flatness on the open unit ball. -/
def Flat (A : Symbols) : Prop :=
  ∀ (a b i j : Fin 4) (ψ : V → ℝ), IsC1TestOn (Metric.ball 0 1) ψ →
    weakCurvature A a b i j ψ = 0

/-- Coordinate metric entries from the same chart differential as the
volume density. The coordinate center and scale are allowed to vary. -/
def entry (g : LorentzianMetric I₄ M) (e : OpenPartialHomeomorph M V)
    (i j : Fin 4) (y : V) : ℝ := chartGram g.toPseudoRiemannianMetric e y i j

abbrev MetricArray := V → Matrix (Fin 4) (Fin 4) ℝ

/-- Regularity of the *limit* only. Finite regularity matters for models
which are constructed with a large finite number of derivatives. -/
def Profile (G : MetricArray) : Prop :=
  (∀ y ∈ patch, (G y).IsSymm ∧ IsUnit (G y).det) ∧
  ∀ i j, ∀ y ∈ patch, ContDiffAt ℝ 2 (fun x => G x i j) y

/-- The ordinary coordinate Riemann tensor computed from the limiting
metric using Core's Levi-Civita and curvature formulas. -/
def profileRiemann (G : MetricArray) (y : V) (a b i j : Fin 4) : ℝ :=
  Coordinate.riemann (Coordinate.partialAlong axes)
    (Coordinate.christoffel (Coordinate.partialAlong axes) G) y a b i j

/-- C¹ convergence of the metrics after a positive constant normalization
on each zoom. No control of second derivatives, curvature, or Christoffel
symbols is stipulated. -/
def MetricLimit (g : LorentzianMetric I₄ M) (e : ℕ → OpenPartialHomeomorph M V)
    (G : MetricArray) : Prop :=
  ∃ w : ℕ → ℝ, (∀ n, 0 < w n) ∧ ∀ i j,
    TendstoUniformlyOn (fun n y => w n * entry g (e n) i j y) (fun y => G y i j)
      atTop patch ∧
    ∀ k, TendstoUniformlyOn
      (fun n y => w n * fderiv ℝ (entry g (e n) i j) y (axes k))
      (fun y => fderiv ℝ (fun y => G y i j) y (axes k)) atTop patch

/-- Around each nonflat L² connection on the unit ball there is a
positive radius, independent of the spacetime, observer and chart
distortion, within which the Christoffel symbols can occur only finitely
often on any such zoom sequence. In particular every strong L² limit
is distributionally flat. The hypotheses hold throughout the region,
including between zooms. On its incoming affine null collar they
allow scaled transverse and angular observer rates growing as
q^(-1/2) and q^(-1/4), respectively, where
q = w/u tends to zero at the face. The zooms may be subsequential.
The Levi-Civita connection is quantified explicitly
so that it is the same one in all curvature, observer and limit expressions.

The two metric formulations follow from this one connection obstruction.
Under C¹ convergence of normalized metrics a nondegenerate C² limit has
zero classical curvature. For a smooth comparison spacetime this is also
stated directly for the intrinsic curvature operator. Neither conclusion
requires the limit to be vacuum or self-similar. -/
def Claim.noNonflatTangent.{u,v} : Prop :=
  ∃ ε : Symbols → ℝ, (∀ A, 0 < ε A) ∧
  ∀ {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace V X] [IsManifold I₄ ∞ X]
    (g : LorentzianMetric I₄ X)
    (D : CovariantDerivative I₄ V (TangentSpace I₄ : X → Type _))
    (_ : g.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
    (hs : ∀ U : Set X, IsOpen U → ContMDiffCovariantDerivativeOn V ∞ D.toFun U)
    (_ : ∀ p, ricciTensor D hs ht p = 0)
    (r : Region g D) (z : Zooms r),
    (∀ A : Symbols, (∀ a i b, MemLp (A a i b) 2 (volume.restrict patch)) →
      (∃ᶠ n in atTop, Near (coefficients D (z.e n)) A (ε A)) → Flat A) ∧
    (∀ G : MetricArray, Profile G → MetricLimit g z.e G →
      ∀ y ∈ Metric.ball (0 : V) 1, ∀ a b i j, profileRiemann G y a b i j = 0) ∧
    (∀ {Y : Type v} [TopologicalSpace Y] [ChartedSpace V Y] [IsManifold I₄ ∞ Y]
      (g' : LorentzianMetric I₄ Y)
      (D' : CovariantDerivative I₄ V (TangentSpace I₄ : Y → Type _))
      (_ : g'.toPseudoRiemannianMetric.Compatible D') (ht' : D'.torsion = 0)
      (hs' : ∀ U : Set Y, IsOpen U → ContMDiffCovariantDerivativeOn V ∞ D'.toFun U)
      (e' : OpenPartialHomeomorph Y V) (_ : e' ∈ IsManifold.maximalAtlas I₄ ∞ Y)
      (_ : patch ⊆ e'.target),
      MetricLimit g z.e (chartGram g'.toPseudoRiemannianMetric e') →
      ∀ y ∈ Metric.ball (0 : V) 1, curvatureTensor D' hs' ht' (e'.symm y) = 0)

end TruthMines.Results.VacuumSimilarityRigidity
