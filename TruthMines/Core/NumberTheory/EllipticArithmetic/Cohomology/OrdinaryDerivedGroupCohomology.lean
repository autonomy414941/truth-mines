/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.QuotientDerivedInvariants
public import TruthMines.Core.CategoryTheory.ProjectiveExtComparison
public import TruthMines.Core.CategoryTheory.RepresentedRightDerived
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives

/-! The ordinary cohomology of an arbitrary group with integral
coefficients is naturally the right derived functor of Mathlib's
actual invariants functor. The positive-degree comparison connects
both to native derived-category Ext using the genuine bar
projective resolution and injective resolutions. -/

@[expose] public noncomputable section

open CategoryTheory Abelian Limits HomologicalComplex
open TruthMines.Core.CategoryTheory.ProjectiveExtComparison
open TruthMines.Core.CategoryTheory.RepresentedRightDerived
open TruthMines.Core.CategoryTheory.DerivedExactPostcomposition

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

variable (G : Type) [Group G]

set_option backward.isDefEq.respectTransparency false

instance nativeRepHasExt : HasExt.{0} (Rep.{0} ℤ G) :=
  hasExt_of_enoughProjectives _

/-- Integral group cohomology as an actual functor on representations,
with Mathlib's coefficient action on inhomogeneous cochains. -/
def ordinaryGroupCohomologyFunctor (n : ℕ) : Rep.{0} ℤ G ⥤ ModuleCat ℤ where
  obj A := groupCohomology A n
  map f := groupCohomology.map (MonoidHom.id G) f n
  map_id A := by
    change homologyMap (groupCohomology.cochainsMap (MonoidHom.id G) (𝟙 A)) n = _
    rw [groupCohomology.cochainsMap_id, homologyMap_id]
    rfl
  map_comp f g := by
    change homologyMap (groupCohomology.cochainsMap (MonoidHom.id G) (f ≫ g)) n =
      homologyMap (groupCohomology.cochainsMap (MonoidHom.id G) f) n ≫
        homologyMap (groupCohomology.cochainsMap (MonoidHom.id G) g) n
    rw [groupCohomology.cochainsMap_id_comp, homologyMap_comp]

/-- Evaluation at one on an ordinary integer-linear morphism. -/
def integerModuleEvalOne (V : ModuleCat.{0} ℤ) :
    (ModuleCat.of ℤ ℤ ⟶ V) ≃+ V where
  toFun f := f 1
  invFun v := ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ V v)
  left_inv f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    exact LinearMap.toSpanSingleton_apply_one ℤ V (f 1)
  right_inv v := by
    exact LinearMap.toSpanSingleton_apply_one ℤ V v
  map_add' _ _ := rfl

/-- The native trivial representation represents the underlying
abelian group of the invariants functor, by the existing
invariants adjunction and evaluation of a linear map at one. -/
def invariantsRepresentingEquiv (A : Rep.{0} ℤ G) :
    (Rep.trivial ℤ G ℤ ⟶ A) ≃+ ((Rep.invariantsFunctor ℤ G).obj A) := by
  letI := (Rep.invariantsAdjunction ℤ G).left_adjoint_additive
  exact ((Rep.invariantsAdjunction ℤ G).homAddEquiv (ModuleCat.of ℤ ℤ) A).trans
    (integerModuleEvalOne _)

theorem invariantsRepresentingEquiv_natural {A B : Rep.{0} ℤ G} (f : A ⟶ B)
    (g : Rep.trivial ℤ G ℤ ⟶ A) :
    invariantsRepresentingEquiv G B (g ≫ f) =
      (Rep.invariantsFunctor ℤ G).map f (invariantsRepresentingEquiv G A g) := by
  apply Subtype.ext
  change (g ≫ f).hom 1 = f.hom (g.hom 1)
  rfl

/-- Applying the existing represented derived-functor theorem to
the abelian-group-valued invariants functor. -/
def invariantsDerivedExtIso (n : ℕ) :
    (Rep.invariantsFunctor ℤ G).rightDerived n ⋙ forget₂ (ModuleCat ℤ) Ab ≅
      extFunctorObj (Rep.trivial ℤ G ℤ) n :=
  (rightDerivedExactPostcompIso (Rep.invariantsFunctor ℤ G)
    (forget₂ (ModuleCat ℤ) Ab) n).symm ≪≫
    rightDerivedRepresentedIso (Rep.trivial ℤ G ℤ)
      (Rep.invariantsFunctor ℤ G ⋙ forget₂ (ModuleCat ℤ) Ab)
      (invariantsRepresentingEquiv G) (invariantsRepresentingEquiv_natural G) n

local instance nativeRepIntegralLinear : Linear ℤ (Rep.{0} ℤ G) := Rep.instLinear

/-- The inverse of the actual bar/inhomogeneous cochain isomorphism
is natural in all coefficient morphisms. -/
theorem barCochainIso_inv_natural {A B : Rep.{0} ℤ G} (f : A ⟶ B) :
    projectiveHomMap (Rep.barResolution ℤ G) A f ≫ (groupCohomology.inhomogeneousCochainsIso B).inv =
      (groupCohomology.inhomogeneousCochainsIso A).inv ≫ groupCohomology.cochainsMap (MonoidHom.id G) f := by
  ext i
  rfl

theorem barCochainIso_hom_natural {A B : Rep.{0} ℤ G} (f : A ⟶ B) :
    groupCohomology.cochainsMap (MonoidHom.id G) f ≫ (groupCohomology.inhomogeneousCochainsIso B).hom =
      (groupCohomology.inhomogeneousCochainsIso A).hom ≫ projectiveHomMap (Rep.barResolution ℤ G) A f := by
  apply (cancel_mono (groupCohomology.inhomogeneousCochainsIso B).inv).1
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.assoc,
    barCochainIso_inv_natural G f, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]

/-- Native positive-degree group cohomology compared with the new
derived-category Ext, naturally in the coefficient representation. -/
def groupCohomologyExtIso (n : ℕ) :
    ordinaryGroupCohomologyFunctor G (n+1) ⋙ forget₂ (ModuleCat ℤ) Ab ≅
      extFunctorObj (Rep.trivial ℤ G ℤ) (n+1) :=
  NatIso.ofComponents (fun A =>
    (forget₂ (ModuleCat ℤ) Ab).mapIso
      ((homologyFunctor (ModuleCat ℤ) (.up ℕ) (n+1)).mapIso
        (groupCohomology.inhomogeneousCochainsIso A) ≪≫
          projectiveHomologyExtIso (Rep.barResolution ℤ G) A n)) (by
    intro A B f
    ext x
    have h := congrArg (fun ψ => homologyMap ψ (n+1)) (barCochainIso_hom_natural G f)
    simp only [homologyMap_comp] at h
    have hx := ConcreteCategory.congr_hom h x
    simp only [ConcreteCategory.comp_apply] at hx
    change projectiveHomologyToExt (Rep.barResolution ℤ G) B n
      (homologyMap (groupCohomology.inhomogeneousCochainsIso B).hom (n+1)
        (homologyMap (groupCohomology.cochainsMap (MonoidHom.id G) f) (n+1) x)) =
      (projectiveHomologyToExt (Rep.barResolution ℤ G) A n
        (homologyMap (groupCohomology.inhomogeneousCochainsIso A).hom (n+1) x)).comp
          (Abelian.Ext.mk₀ f) (add_zero (n+1))
    rw [hx]
    exact projectiveHomologyToExt_natural _ _ f n _)

/-- In degree zero the comparison is the native invariant
identification, while positive degrees use the two canonical
Ext comparisons. -/
def ordinaryDerivedGroupCohomologyIso (n : ℕ) :
    (Rep.invariantsFunctor ℤ G).rightDerived n ≅ ordinaryGroupCohomologyFunctor G n :=
  match n with
  | 0 => (Rep.invariantsFunctor ℤ G).rightDerivedZeroIsoSelf ≪≫
      (NatIso.ofComponents (fun A => groupCohomology.H0Iso A)
        (by intro A B f; exact groupCohomology.map_id_comp_H0Iso_hom f)).symm
  | n+1 =>
    let e := invariantsDerivedExtIso G (n+1) ≪≫ (groupCohomologyExtIso G n).symm
    NatIso.ofComponents
      (fun A => (forget₂ (ModuleCat ℤ) Ab).preimageIso (e.app A))
      (by
        intro A B f
        apply (forget₂ (ModuleCat ℤ) Ab).map_injective
        rw [Functor.map_comp, Functor.map_comp, Functor.preimageIso_hom, Functor.preimageIso_hom,
          Functor.map_preimage, Functor.map_preimage]
        exact e.hom.naturality f)

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
