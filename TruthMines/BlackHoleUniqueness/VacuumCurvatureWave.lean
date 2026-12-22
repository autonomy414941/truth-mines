module

public import TruthMines.Core.Geometry.Lorentzian.CurvatureHessian
public import TruthMines.BlackHoleUniqueness.Defs
public import TruthMines.Core.Geometry.Lorentzian.BelRobinson

/-!
# Covariant nonlinear wave equation of actual vacuum curvature

This file states the full intrinsic curvature wave equation on an arbitrary
smooth Lorentzian four-manifold. It uses the same curvature sign and slots as
the existing chart bridge. The equation is tested in every tangent basis,
including nonorthogonal and null bases, by raising the true dual covectors.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle FiberBundle
open scoped Manifold ContDiff Topology BigOperators
open TruthMines.Core.Geometry.Lorentzian TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
namespace TruthMines.BlackHoleUniqueness.ManifoldVacuumCurvatureWave
local notation "I₄" => 𝓘(ℝ,Vec4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
local notation "Fld" => PseudoRiemannianMetric.TangentField I₄ M

/-- The two explicit nonlinear contractions, evaluated against a fourth
tangent vector. The bracket in the first term is the commutator of the actual
tangent endomorphisms `R(s,a)` and `R(t,b)`, in that order. -/
def quadraticSource (g : LorentzianMetric I₄ M)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _))
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn Vec4 ∞ D.toFun U)
    (ht : D.torsion = 0) (p : M) (a b c d : TangentSpace I₄ p) : ℝ :=
  let R := curvatureTensor D hs ht p
  traceContraction (g.toPseudoRiemannianMetric.musical p).symm fun s t =>
    g.form p ((2 : ℝ) • (R s a (R t b c) - R t b (R s a c)) + R s (R a b t) c) d

/-- In every basis and for every choice of local smooth fields extending its
primal vectors and raised covectors, the inverse-metric trace of the genuine
second covariant derivative equals the same pointwise quadratic source.
The other three input fields may be any smooth germs on the specified open set. -/
def WaveOnTestFields4 (g : LorentzianMetric I₄ M)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _))
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn Vec4 ∞ D.toFun U)
    (ht : D.torsion = 0) : Prop :=
  ∀ U : Set M, IsOpen U → ∀ p ∈ U,
    ∀ (e : Module.Basis (Fin 4) ℝ (TangentSpace I₄ p)) (F G : Fin 4 → Fld),
    (∀ i, ContMDiffOn I₄ (𝓘(ℝ,Vec4)).tangent ∞ (fun q => TotalSpace.mk' Vec4 q (F i q)) U) → (∀ i, ContMDiffOn I₄ (𝓘(ℝ,Vec4)).tangent ∞ (fun q => TotalSpace.mk' Vec4 q (G i q)) U) →
    (∀ i, F i p = e i) →
    (∀ i, G i p = (g.toPseudoRiemannianMetric.musical p).symm (e.coord i)) →
    ∀ (X Y Z : Fld), ContMDiffOn I₄ (𝓘(ℝ,Vec4)).tangent ∞ (fun q => TotalSpace.mk' Vec4 q (X q)) U → ContMDiffOn I₄ (𝓘(ℝ,Vec4)).tangent ∞ (fun q => TotalSpace.mk' Vec4 q (Y q)) U → ContMDiffOn I₄ (𝓘(ℝ,Vec4)).tangent ∞ (fun q => TotalSpace.mk' Vec4 q (Z q)) U →
    ∀ d : TangentSpace I₄ p,
      (∑ i : Fin 4, g.form p (CurvatureHessian.secondOnFields D hs ht (F i) (G i) X Y Z p) d) =
        quadraticSource g D hs ht p (X p) (Y p) (Z p) d

/-- Full, unrestricted classical vacuum target; no Bianchi derivative, wave
equation, distinguished chart, or gauge condition is a hypothesis. -/
def VacuumCurvatureWave4.{u} : Prop :=
  ∀ {N : Type u} [TopologicalSpace N] [ChartedSpace Vec4 N] [IsManifold I₄ ∞ N]
    (g : LorentzianMetric I₄ N)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : N → Type _))
    (_ : g.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
    (hs : ∀ U : Set N, IsOpen U → ContMDiffCovariantDerivativeOn Vec4 ∞ D.toFun U)
    (_ : ∀ p : N, ricciTensor D hs ht p = 0), WaveOnTestFields4 g D hs ht

end TruthMines.BlackHoleUniqueness.ManifoldVacuumCurvatureWave
