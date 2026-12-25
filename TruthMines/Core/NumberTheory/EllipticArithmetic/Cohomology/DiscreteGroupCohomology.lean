/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.DiscreteResolutionFunctions
public import TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

/-!
# Continuous cohomology of a discrete group

The native homogeneous continuous complex on a discrete group is
canonically the usual inhomogeneous group cochain complex. The
comparison commutes with the actual functoriality maps in both the
group and its coefficient representation, in every degree.
-/

@[expose] public noncomputable section

open CategoryTheory TopRep ContRepresentation HomologicalComplex
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

universe u

variable {k G : Type u} [CommRing k] [TopologicalSpace k]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [DiscreteTopology G]

/-- Canonical identification of the true native continuous cochains
with the usual inhomogeneous cochains on a discrete group. -/
def discreteContinuousCochainsIso (A : TopRep.{u} k G) :
    ((forget₂ (TopModuleCat.{u} k) (ModuleCat.{u} k)).mapHomologicalComplex (ComplexShape.up ℕ)).obj (homogeneousCochains A) ≅
      groupCohomology.inhomogeneousCochains (underlyingRep A) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (resolutionInhomEquiv A n).toModuleIso) (by
      intro i j hij
      subst hij
      rw [groupCohomology.inhomogeneousCochains.d_def]
      ext x v
      change _ = resolutionToInhom A (i+1) ((homogeneousCochains A).d i (i+1) x) v
      exact (resolutionToInhom_d A i x v).symm)

/-- The comparison commutes with both group and coefficient maps. -/
theorem discreteContinuousCochainsIso_natural {H : Type u} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [DiscreteTopology H] {A : TopRep.{u} k G}
    {B : TopRep.{u} k H} (φ : H →ₜ* G) (f : res φ A ⟶ B) :
    ((forget₂ (TopModuleCat.{u} k) (ModuleCat.{u} k)).mapHomologicalComplex (ComplexShape.up ℕ)).map
        (ContinuousCohomology.cochainsMap φ f) ≫ (discreteContinuousCochainsIso B).hom =
      (discreteContinuousCochainsIso A).hom ≫
        groupCohomology.cochainsMap (φ : H →* G) (Rep.ofHom f.hom.toIntertwiningMap) := by
  ext n : 1
  apply ModuleCat.hom_ext
  ext x : 1
  apply groupCohomology.inhomogeneousCochains.ext
  intro v
  exact resolutionToInhom_map φ f n x v

/-- Continuous cohomology (with its topology forgotten) is the actual
ordinary group cohomology in every degree for a discrete group. -/
def discreteContinuousCohomologyEquiv (A : TopRep.{u} k G) (n : ℕ) :
    (continuousCohomology n A : Type u) ≃ₗ[k] groupCohomology (underlyingRep A) n :=
  (((homogeneousCochains A).sc n).mapHomologyIso (forget₂ (TopModuleCat.{u} k) (ModuleCat.{u} k))).symm.toLinearEquiv.trans
    (homologyMapIso (discreteContinuousCochainsIso A) n).toLinearEquiv

set_option backward.isDefEq.respectTransparency false in
/-- The canonical comparison identifies the native continuous map
with the ordinary group cohomology map. -/
theorem discreteContinuousCohomologyEquiv_natural {H : Type u} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [DiscreteTopology H] {A : TopRep.{u} k G}
    {B : TopRep.{u} k H} (φ : H →ₜ* G) (f : res φ A ⟶ B) (n : ℕ)
    (x : continuousCohomology n A) :
    discreteContinuousCohomologyEquiv B n (ContinuousCohomology.map φ f n x) =
      groupCohomology.map (φ : H →* G) (Rep.ofHom f.hom.toIntertwiningMap) n
        (discreteContinuousCohomologyEquiv A n x) := by
  let g := ContinuousCohomology.cochainsMap φ f
  let h := ((forget₂ (TopModuleCat.{u} k) (ModuleCat.{u} k)).mapHomologicalComplex (ComplexShape.up ℕ)).map g
  let h' : groupCohomology.inhomogeneousCochains (underlyingRep A) ⟶
      groupCohomology.inhomogeneousCochains (underlyingRep B) :=
    groupCohomology.cochainsMap (φ : H →* G) (Rep.ofHom f.hom.toIntertwiningMap)
  let e := (discreteContinuousCochainsIso A).hom
  let e' := (discreteContinuousCochainsIso B).hom
  let U := forget₂ (TopModuleCat.{u} k) (ModuleCat.{u} k)
  let iA := (((homogeneousCochains A).sc n).mapHomologyIso U).inv
  let iB := (((homogeneousCochains B).sc n).mapHomologyIso U).inv
  have h₁ : U.map (ContinuousCohomology.map φ f n) ≫ iB =
      iA ≫ homologyMap h n :=
    ShortComplex.mapHomologyIso_inv_naturality (F := U)
      ((shortComplexFunctor (TopModuleCat.{u} k) (ComplexShape.up ℕ) n).map g)
  have h₂ : h ≫ e' = e ≫ h' := discreteContinuousCochainsIso_natural φ f
  have h₃ : homologyMap h n ≫ homologyMap e' n = homologyMap e n ≫ homologyMap h' n := by
    rw [← homologyMap_comp, ← homologyMap_comp, h₂]
  have h₄ : U.map (ContinuousCohomology.map φ f n) ≫ iB ≫ homologyMap e' n =
      iA ≫ homologyMap e n ≫ homologyMap h' n := by
    rw [← Category.assoc, h₁, Category.assoc, h₃]
  exact congrArg (fun q => q x) h₄

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
