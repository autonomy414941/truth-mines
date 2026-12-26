module
public import TruthMines.Core.Geometry.EtaleMotives.FiniteEtaleTrace
public import TruthMines.Core.Geometry.EtaleMotives.EtaleClosedImmersionCohomology
public import Mathlib.CategoryTheory.Abelian.RightDerived
/-!
# Finite étale trace in all cohomological degrees

Stacks Project, Section 59.66. Since the actual inverse image
and finite étale direct image are exact, the native Ext adjunction
identifies the downstairs cohomology of the direct image with
the genuine cohomology upstairs. The restriction and trace maps
therefore give the multiplication-by-degree identity in every
degree for every abelian étale sheaf.
-/
@[expose] public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TruthMines.Core.Geometry.EtaleMotives
open TruthMines.Core.Geometry.EtaleMotives.ClosedImmersionDirectImage
noncomputable section
universe u
open TruthMines.Core.Geometry.EtaleMotives.EtaleSeparatedShriekDirect
open TruthMines.Core.Geometry.EtaleMotives.FiniteEtaleTrace
open TruthMines.Core.Geometry.EtaleMotives.EtaleOpenImmersion (restriction)
namespace TruthMines.Core.Geometry.EtaleMotives.FiniteEtaleCohomologicalTrace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
variable {X : Scheme.{u}}
section CohomTrace
open TruthMines.Core.CategoryTheory.LocalizationShriek
open TruthMines.Core.Geometry.EtaleMotives.EtaleExtensionByZero
open TruthMines.Core.Geometry.EtaleMotives.EtaleInverseImage
open GrothendieckTopology Abelian
variable {U : Scheme.{u}} (f : U ⟶ X) [Etale f] [IsSeparated f] [IsFinite f]
def finiteExtAdjunctionIso (M : Sheaf X.smallEtaleTopology Ab.{u}) (n : ℕ) :
    extFunctorObj ((etaleInverseImage f Ab.{u}).obj M) n ≅
      etaleDirectImage f ⋙ extFunctorObj M n :=
  NatIso.ofComponents (fun F =>
    (etaleInverseAdjunction f Ab.{u}).extEquiv.toAddCommGrpIso) (by
    intro F G a
    apply ConcreteCategory.hom_ext
    intro e
    exact (etaleInverseAdjunction f Ab.{u}).extEquiv_naturality_right₀ e a)

/-- Actual étale cohomology of the finite étale direct image, in every degree, is cohomology upstairs. -/
def finiteCohomologyIso (n : ℕ) :
    etaleDirectImage (C := Ab.{u}) f ⋙ Sheaf.functorH X.smallEtaleTopology n ≅
      Sheaf.functorH U.smallEtaleTopology n := by
  let M := (constantSheaf X.smallEtaleTopology Ab.{u}).obj (AddCommGrpCat.of (ULift ℤ))
  let c := (inverseConstantSheafIso f).app (AddCommGrpCat.of (ULift ℤ))
  exact (finiteExtAdjunctionIso f M n).symm ≪≫ (extFunctor n).mapIso c.op.symm

def finiteCohomologyEquiv (F : Sheaf U.smallEtaleTopology Ab.{u}) (n : ℕ) :
    Sheaf.H ((etaleDirectImage f).obj F) n ≃+ Sheaf.H F n :=
  ((finiteCohomologyIso f n).app F).addCommGroupIsoToAddEquiv

variable (G : Sheaf X.smallEtaleTopology Ab.{u}) (n : ℕ)
def cohomRestriction : Sheaf.H G n →+ Sheaf.H ((restriction f).obj G) n :=
  (finiteCohomologyEquiv f ((restriction f).obj G) n).toAddMonoidHom.comp
    ((Sheaf.functorH X.smallEtaleTopology n).map (restrictionUnit f G)).hom

def cohomTrace : Sheaf.H ((restriction f).obj G) n →+ Sheaf.H G n :=
  ((Sheaf.functorH X.smallEtaleTopology n).map (trace f G)).hom.comp
    (finiteCohomologyEquiv f ((restriction f).obj G) n).symm.toAddMonoidHom

/-- Restriction followed by trace is multiplication by the actual geometric degree in every degree. -/
theorem cohomTrace_restriction (d : ℕ)
    (hd : ∀ {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X),
      Nat.card (geometricLift f s) = d) (x : Sheaf.H G n) :
    cohomTrace f G n (cohomRestriction f G n x) = d • x := by
  change Sheaf.H.map (trace f G) n
    ((finiteCohomologyEquiv f ((restriction f).obj G) n).symm
      (finiteCohomologyEquiv f ((restriction f).obj G) n (Sheaf.H.map (restrictionUnit f G) n x))) = _
  rw [AddEquiv.symm_apply_apply]
  change (((Sheaf.functorH X.smallEtaleTopology n).map (restrictionUnit f G)) ≫
    ((Sheaf.functorH X.smallEtaleTopology n).map (trace f G))) x = _
  rw [← Functor.map_comp,restrictionTrace_degree f G d hd]
  rw [Functor.map_nsmul]
  change d • Sheaf.H.map (𝟙 G) n x = d • x
  rw [Sheaf.H.map_id_apply]

/-- The trace method: restriction is injective whenever the degree is invertible on the coefficients. -/
theorem cohomRestriction_injective (d : ℕ)
    (hd : ∀ {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X),
      Nat.card (geometricLift f s) = d) [IsIso (d • 𝟙 G)] :
    Function.Injective (cohomRestriction f G n) := by
  have hmul (x : Sheaf.H G n) : Sheaf.H.map (d • 𝟙 G) n x = d • x := by
    change ((Sheaf.functorH X.smallEtaleTopology n).map (d • 𝟙 G)) x = _
    rw [Functor.map_nsmul]
    change d • Sheaf.H.map (𝟙 G) n x = d • x
    rw [Sheaf.H.map_id_apply]
  intro x y hxy
  apply (AddCommGrpCat.mono_iff_injective ((Sheaf.functorH X.smallEtaleTopology n).map (d • 𝟙 G))).1 inferInstance
  change Sheaf.H.map (d • 𝟙 G) n x = Sheaf.H.map (d • 𝟙 G) n y
  rw [hmul,hmul,← cohomTrace_restriction f G n d hd x,← cohomTrace_restriction f G n d hd y,hxy]

/-- All positive higher direct images of an abelian sheaf under a finite étale map vanish. -/
theorem higherFiniteDirectImageZero (F : Sheaf U.smallEtaleTopology Ab.{u}) (n : ℕ) :
    IsZero (((etaleDirectImage (C := Ab.{u}) f).rightDerived (n+1)).obj F) := by
  let I := injectiveResolution F
  let D := etaleDirectImage (C := Ab.{u}) f
  have h : IsZero (I.cocomplex.homology (n+1)) :=
    (HomologicalComplex.exactAt_iff_isZero_homology _ _).1 (I.cocomplex_exactAt_succ n)
  have h' := D.map_isZero h
  have h'' : IsZero (((D.mapHomologicalComplex (.up ℕ)).obj I.cocomplex).homology (n+1)) :=
    h'.of_iso ((I.cocomplex.sc (n+1)).mapHomologyIso D)
  exact h''.of_iso (I.isoRightDerivedObj D (n+1))

end CohomTrace

end TruthMines.Core.Geometry.EtaleMotives.FiniteEtaleCohomologicalTrace
