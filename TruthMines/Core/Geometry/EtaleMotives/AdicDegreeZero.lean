module

public import TruthMines.Core.Geometry.EtaleMotives.AdicCohomologyFunctor

/-!
# Degree zero is the module of actual coefficient functions

The terminal pro-étale object is the identity scheme. The native
degree-zero Ext isomorphism identifies cohomology with its continuous
coefficient functions, and it intertwines the coefficient scalar action.
-/

@[expose] public section

open CategoryTheory Limits Opposite
open AlgebraicGeometry

universe u
noncomputable section
namespace TruthMines.Core.Geometry.EtaleMotives

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]

/-- The ordinary global-sections interpretation of degree-zero adic cohomology,
including its actual scalar structure. -/
def cohomZeroEquiv (X : Scheme.{u}) : CoeffCohomology R X 0 ≃ₗ[R] C(X, R) where
  toAddEquiv :=
    (show CoeffCohomology R X 0 ≃+ ULift.{u+1} C(X, R) from
      Sheaf.H.equiv₀ (adicCoeff R X) (isTerminalProEt X)).trans AddEquiv.ulift
  map_smul' r x := by
    have h := Sheaf.H.equiv₀_naturality
      (hT := isTerminalProEt X) (f := coefficientScalar R X r) x
    let e : CoeffCohomology R X 0 ≃+ ULift.{u+1} C(X, R) :=
      Sheaf.H.equiv₀ (adicCoeff R X) (isTerminalProEt X)
    change ULift.up (r • (e x).down) = e (r • x) at h
    change (e (r • x)).down = r • (e x).down
    exact congrArg ULift.down h.symm

/-- The theory has a nontrivial degree-zero group on every nonempty scheme
with nontrivial coefficients. -/
theorem nontrivial_cohomZero (X : Scheme.{u}) [Nonempty X] [Nontrivial R] :
    Nontrivial (CoeffCohomology R X 0) :=
  (cohomZeroEquiv R X).symm.injective.nontrivial

end TruthMines.Core.Geometry.EtaleMotives
