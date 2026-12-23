module

public import TruthMines.Core.Geometry.Lorentzian.CurvatureTensor

/-! # The optical Riccati identity for the intrinsic connection
We use the project's curvature sign convention: `R(X,K)K` is the term
entering with a minus sign in the evolution of the optical endomorphism.
-/
@[expose] public noncomputable section
open Set Bundle FiberBundle
open scoped Manifold ContDiff Topology
namespace TruthMines.Core.Geometry.Lorentzian.NullOptics
open CurvatureOperator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
local notation "Field" => PseudoRiemannianMetric.TangentField I M

/-- For the actual endomorphism `B X = ∇_X K`, its covariant derivative
in direction `K` is `∇ acceleration - B² - R(·,K)K`. In particular
the acceleration term drops on an affinely parametrized geodesic congruence. -/
theorem covariant_optical_riccati (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (ht : D.torsion = 0) (X K : Field) (p : M)
    (hX : MDiffAt (T% X) p) (hK : MDiffAt (T% K) p) :
    D (along D X K) p (K p) - D K p (along D K X p) =
      D (along D K K) p (X p) - D K p (D K p (X p)) - curvature D X K K p := by
  have hb := D.torsion_eq_zero_iff.mp ht hX hK
  change D (along D X K) p (K p) - D K p (D X p (K p)) =
    D (along D K K) p (X p) - D K p (D K p (X p)) -
      (D (along D K K) p (X p) - D (along D X K) p (K p) -
        D K p (VectorField.mlieBracket I X K p))
  rw [← hb, map_sub]
  abel

end TruthMines.Core.Geometry.Lorentzian.NullOptics
