module

public import TruthMines.Results.BlackHoleUniqueness.ManifoldVacuumBianchi
public import TruthMines.Core.Geometry.Lorentzian.BelRobinsonDivergence

/-!
# Conservation goal for the quadratic vacuum Bel–Robinson tensor

Senovilla, *Super-energy tensors*, Theorem 6.1 and Proposition 6.1: in particular,
the four-dimensional Bel–Robinson tensor of an actual Ricci-flat metric has
zero covariant divergence. This goal concerns the specified metric and
connection, not an independent Weyl field, a flat model or a global flux law.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Bundle
open scoped Manifold ContDiff
open TruthMines.Core.Geometry.Lorentzian TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
namespace TruthMines.BlackHoleUniqueness.ManifoldVacuumSuperenergy
local notation "I₄" => 𝓘(ℝ,Vec4)

/-- The local conservation law for this particular metric and this particular
connection. Restricting the test fields to an open set does not require a
global extension of their smoothness. -/
def ConservedOnTestFields4 {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    (g : LorentzianMetric I₄ M)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _))
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn Vec4 ∞ D.toFun U) (ht : D.torsion = 0) : Prop :=
  ∀ U : Set M, IsOpen U →
      ∀ p ∈ U, ∀ X Y Z : PseudoRiemannianMetric.TangentField I₄ M,
        ContMDiffOn I₄ (𝓘(ℝ,Vec4)).tangent ∞ (fun q => TotalSpace.mk' Vec4 q (X q)) U →
        ContMDiffOn I₄ (𝓘(ℝ,Vec4)).tangent ∞ (fun q => TotalSpace.mk' Vec4 q (Y q)) U →
        ContMDiffOn I₄ (𝓘(ℝ,Vec4)).tangent ∞ (fun q => TotalSpace.mk' Vec4 q (Z q)) U →
        BelRobinson.physicalDivergence g D hs ht X Y Z p = 0

/-- Full target: all smooth real four-dimensional Ricci-flat Lorentzian
spacetimes, their supplied Levi–Civita connection, all open sets, and every
triple of smooth test fields on the open set. No conservation is assumed. -/
def VacuumBelRobinsonConservation4.{u} : Prop :=
  ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    (g : LorentzianMetric I₄ M)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _))
    (_ : g.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn Vec4 ∞ D.toFun U)
    (_ : ∀ q : M, ricciTensor D hs ht q = 0), ConservedOnTestFields4 g D hs ht

end TruthMines.BlackHoleUniqueness.ManifoldVacuumSuperenergy
