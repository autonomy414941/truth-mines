module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProEtaleConstantPullback
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.AdicCoefficientPullback
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.AdicExtTransport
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
open _root_.AlgebraicGeometry

universe u
noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
variable {X Y Z : Scheme.{u}}

/-- The actual inverse-image functor of a scheme morphism on the small
pro-étale site is exact and additive (Stacks Project, Tag 098T, part 2). -/
theorem proEtaleInverseImage_exact (f : X ⟶ Y) :
    (invImage f).Additive ∧ PreservesFiniteLimits (invImage f) ∧
      PreservesFiniteColimits (invImage f) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- Direct pullback of every abelian sheaf cohomology class into the
cohomology of its genuine inverse-image sheaf. -/
def sheafCohomPullback (f : X ⟶ Y) (F : proAb Y) (n : ℕ) :
    F.H n →+ ((invImage f).obj F).H n :=
  extMapEndpoints (invImage f) (constantBack f) (𝟙 ((invImage f).obj F)) n

/-- Pullback on the actual topological coefficient cohomology groups. -/
def cohomPullbackAdd (f : X ⟶ Y) (n : ℕ) :
    CoeffCohomology R Y n →+ CoeffCohomology R X n :=
  (Sheaf.H.map (coefficientForward R f) n).comp (sheafCohomPullback f (adicCoeff R Y) n)

lemma cohomPullbackAdd_apply (f : X ⟶ Y) (n : ℕ) (x : CoeffCohomology R Y n) :
    cohomPullbackAdd R f n x =
      extMapEndpoints (invImage f) (constantBack f) (coefficientForward R f) n x := by
  change (extMapEndpoints (invImage f) (constantBack f) (𝟙 ((invImage f).obj (adicCoeff R Y)))
    n x).comp (Ext.mk₀ (coefficientForward R f)) (add_zero n) = _
  simp only [extMapEndpoints_apply, Ext.comp_mk₀_id]

lemma cohomPullbackAdd_smul (f : X ⟶ Y) (n : ℕ) (r : R) (x : CoeffCohomology R Y n) :
    cohomPullbackAdd R f n (r • x) = r • cohomPullbackAdd R f n x := by
  rw [cohomPullbackAdd_apply, cohomPullbackAdd_apply]
  exact extMapEndpoints_postcomp (invImage f) (constantBack f) (coefficientForward R f)
    (coefficientScalar R Y r) (coefficientScalar R X r) (coefficientForward_scalar R f r) x

/-- The cohomological pullback is linear over its actual topological coefficient ring. -/
def cohomPullback (f : X ⟶ Y) (n : ℕ) :
    CoeffCohomology R Y n →ₗ[R] CoeffCohomology R X n where
  __ := cohomPullbackAdd R f n
  map_smul' := cohomPullbackAdd_smul R f n

lemma cohomPullback_apply (f : X ⟶ Y) (n : ℕ) (x : CoeffCohomology R Y n) :
    cohomPullback R f n x =
      extMapEndpoints (invImage f) (constantBack f) (coefficientForward R f) n x :=
  cohomPullbackAdd_apply R f n x

@[simp]
lemma cohomPullback_id (X : Scheme.{u}) (n : ℕ) (x : CoeffCohomology R X n) :
    cohomPullback R (𝟙 X) n x = x := by
  rw [cohomPullback_apply, constantBack_id, coefficientForward_id]
  exact extMapEndpoints_id (invId X) x

lemma cohomPullback_comp (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) (x : CoeffCohomology R Z n) :
    cohomPullback R (f ≫ g) n x = cohomPullback R f n (cohomPullback R g n x) := by
  simp only [cohomPullback_apply]
  rw [constantBack_comp, coefficientForward_comp, ← Category.assoc (constantBack f)]
  rw [extMapEndpoints_iso (invImage (f ≫ g)) (invComp f g)]
  exact (extMapEndpoints_comp (invImage g) (invImage f) (constantBack g)
    (coefficientForward R g) (constantBack f) (coefficientForward R f) x).symm

lemma cohomPullback_mk₀ (f : X ⟶ Y) (h : constantGenerator Y ⟶ adicCoeff R Y) :
    cohomPullback R f 0 (Ext.mk₀ h) =
      Ext.mk₀ (constantBack f ≫ (invImage f).map h ≫ coefficientForward R f) := by
  rw [cohomPullback_apply, extMapEndpoints_mk₀]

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

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
