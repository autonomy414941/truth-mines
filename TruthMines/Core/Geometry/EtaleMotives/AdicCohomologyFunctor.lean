module

public import TruthMines.Core.Geometry.EtaleMotives.ProEtaleConstantPullback
public import TruthMines.Core.Geometry.EtaleMotives.AdicCoefficientPullback
public import TruthMines.Core.Geometry.EtaleMotives.AdicExtTransport
public import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# Contravariant cohomology with adic coefficients

An exact inverse image transports Ext classes. Compose its image with the
constant-generator comparison in degree zero and the actual topological
coefficient comparison. The resulting maps are scalar linear and are
compatible with identity and composition of arbitrary scheme morphisms.
-/

@[expose] public section
open CategoryTheory Limits Opposite Abelian
open AlgebraicGeometry

universe u
noncomputable section
namespace TruthMines.Core.Geometry.EtaleMotives

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
variable {X Y Z : Scheme.{u}}

/-- Pullback on the actual sheaf cohomology Ext groups. -/
def cohomPullbackAdd (f : X ⟶ Y) (n : ℕ) :
    CoeffCohomology R Y n →+ CoeffCohomology R X n :=
  extMapEndpoints (invImage f) (constantBack f) (coefficientForward R f) n

lemma cohomPullbackAdd_smul (f : X ⟶ Y) (n : ℕ) (r : R) (x : CoeffCohomology R Y n) :
    cohomPullbackAdd R f n (r • x) = r • cohomPullbackAdd R f n x :=
  extMapEndpoints_postcomp (invImage f) (constantBack f) (coefficientForward R f)
    (coefficientScalar R Y r) (coefficientScalar R X r) (coefficientForward_scalar R f r) x

/-- The cohomological pullback is linear over its actual topological coefficient ring. -/
def cohomPullback (f : X ⟶ Y) (n : ℕ) :
    CoeffCohomology R Y n →ₗ[R] CoeffCohomology R X n where
  __ := cohomPullbackAdd R f n
  map_smul' := cohomPullbackAdd_smul R f n

@[simp]
lemma cohomPullback_id (X : Scheme.{u}) (n : ℕ) (x : CoeffCohomology R X n) :
    cohomPullback R (𝟙 X) n x = x := by
  change extMapEndpoints (invImage (𝟙 X)) (constantBack (𝟙 X))
    (coefficientForward R (𝟙 X)) n x = x
  rw [constantBack_id, coefficientForward_id]
  exact extMapEndpoints_id (invId X) x

lemma cohomPullback_comp (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) (x : CoeffCohomology R Z n) :
    cohomPullback R (f ≫ g) n x = cohomPullback R f n (cohomPullback R g n x) := by
  change extMapEndpoints (invImage (f ≫ g)) (constantBack (f ≫ g)) (coefficientForward R (f ≫ g)) n x =
    extMapEndpoints (invImage f) (constantBack f) (coefficientForward R f) n
      (extMapEndpoints (invImage g) (constantBack g) (coefficientForward R g) n x)
  rw [constantBack_comp, coefficientForward_comp, ← Category.assoc (constantBack f)]
  rw [extMapEndpoints_iso (invImage (f ≫ g)) (invComp f g)]
  exact (extMapEndpoints_comp (invImage g) (invImage f) (constantBack g)
    (coefficientForward R g) (constantBack f) (coefficientForward R f) x).symm

/-- The cohomology in a fixed degree is a contravariant functor to coefficient modules. -/
def adicCohomologyFunctor (n : ℕ) : Scheme.{u}ᵒᵖ ⥤ ModuleCat.{u+1} R where
  obj X := ModuleCat.of R (CoeffCohomology R X.unop n)
  map f := ModuleCat.ofHom (cohomPullback R f.unop n)
  map_id X := by ext x; exact cohomPullback_id R X.unop n x
  map_comp f g := by ext x; exact cohomPullback_comp R g.unop f.unop n x

/-- Pullback on Mathlib's integral adic cohomology, with its native underlying group. -/
abbrev ellAdicPullback (l : ℕ) [Fact l.Prime] (f : X ⟶ Y) (n : ℕ) :
    Y.EllAdicCohomology l n →ₗ[ℤ_[l]] X.EllAdicCohomology l n :=
  cohomPullback ℤ_[l] f n

end TruthMines.Core.Geometry.EtaleMotives
