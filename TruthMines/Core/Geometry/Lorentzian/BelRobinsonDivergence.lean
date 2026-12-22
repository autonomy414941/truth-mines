module

public import TruthMines.Core.Geometry.Lorentzian.LoweredRiemann
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Covariant divergence of the physical Bel–Robinson tensor

The scalar being differentiated is the existing inverse-metric contraction
of the *actual* lowered curvature. All four vector arguments are corrected
by the given connection. The divergence then contracts its derivative direction
against its first covariant slot using the true inverse metric.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle FiberBundle
open scoped Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian.BelRobinson
open CurvatureOperator
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)

/-- The covariant derivative of the physical Bel–Robinson tensor applied to four
test fields. The direction is supplied in the last argument. -/
def physicalCovariantRate (g : LorentzianMetric I₀ M)
  (D : CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _))
  (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
  (ht : D.torsion = 0)
    (X Y Z V : PseudoRiemannianMetric.TangentField I₀ M)
    (p : M) (t : TangentSpace I₀ p) : ℝ :=
  let W := loweredRiemann g.toPseudoRiemannianMetric D hs ht
  let B (q : M) (a b c d : TangentSpace I₀ q) : ℝ := belRobinson g (W q) a b c d
  (mvfderiv I₀ (fun q => B q (X q) (Y q) (Z q) (V q)) p t) -
    B p (D X p t) (Y p) (Z p) (V p) -
    B p (X p) (D Y p t) (Z p) (V p) -
    B p (X p) (Y p) (D Z p t) (V p) -
    B p (X p) (Y p) (Z p) (D V p t)

/-- The inverse metric contracts the derivative direction and first covariant
slot of the actual stress tensor. Mathlib's local tangent section extends the
contracted vector; the covariant correction removes its derivative. -/
def physicalDivergence (g : LorentzianMetric I₀ M)
  (D : CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _))
  (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
  (ht : D.torsion = 0)
    (X Y Z : PseudoRiemannianMetric.TangentField I₀ M) (p : M) : ℝ :=
  traceContraction (g.toPseudoRiemannianMetric.musical p).symm fun t u =>
    physicalCovariantRate g D hs ht (extend E u) X Y Z p t

end TruthMines.Core.Geometry.Lorentzian.BelRobinson
