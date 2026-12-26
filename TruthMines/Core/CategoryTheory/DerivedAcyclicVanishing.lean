/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.CategoryTheory.DerivedAcyclicComposition
public import TruthMines.Core.CategoryTheory.DerivedPlusHigherNaturality
public import Mathlib.CategoryTheory.Abelian.RightDerived

/-! Detection of right acyclicity by all ordinary positive right derived functors. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open HomologicalComplex

namespace TruthMines.Core.CategoryTheory

universe u v u' v' w w'

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
variable [EnoughInjectives C]

set_option backward.isDefEq.respectTransparency false

/-- The augmentation of the mapped injective resolution is a quasi-isomorphism
when all positive right derived functors vanish on the resolved object. -/
theorem mapInjectiveResolution_quasiIso_of_vanishing {X : C}
    (I : InjectiveResolution X)
    (h : ∀ n : ℕ, IsZero ((F.rightDerived (n+1)).obj X)) :
    QuasiIso ((F.mapHomologicalComplex (.up ℕ)).map I.ι) := by
  let e := (singleMapHomologicalComplex F (.up ℕ) 0).app X
  let f := e.inv ≫ (F.mapHomologicalComplex (.up ℕ)).map I.ι
  have hf : QuasiIso f := ⟨fun n => by
    cases n with
    | zero =>
      rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
      · rw [ShortComplex.exact_and_mono_f_iff_f_is_kernel]
        refine ⟨?_⟩
        have he : f.f 0 = F.map (I.ι.f 0) := by
          simp [f, e, singleObjXSelf, singleObjXIsoOfEq]
        change IsLimit (KernelFork.ofι (f.f 0) _)
        refine IsLimit.ofIsoLimit (KernelFork.mapIsLimit _ I.isLimitKernelFork F) ?_
        exact Fork.ext (Iso.refl _) (by simp [he])
      all_goals simp [HomologicalComplex.shortComplexFunctor']
    | succ n =>
      rw [quasiIsoAt_iff_exactAt]
      · exact (exactAt_iff_isZero_homology _ _).2
          (IsZero.of_iso (h n) (I.isoRightDerivedObj F (n+1)).symm)
      · exact CochainComplex.exactAt_succ_single_obj _ _⟩
  exact (quasiIso_iff_comp_left e.inv _).1 hf

section Total

variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D]

omit [PreservesFiniteLimits F] in
private theorem singlePlusComputes_iff (X : C) :
    ComputesRightDerived F ((HomotopyCategory.Plus.quotient C).obj
      (⟨(CochainComplex.singleFunctor C 0).obj X, 0, inferInstance⟩ : CochainComplex.Plus C)) ↔
      RightDerivedAcyclic F X := by
  let S : CochainComplex.Plus C := ⟨(CochainComplex.singleFunctor C 0).obj X, 0, inferInstance⟩
  let e := (HomotopyCategory.Plus.quotientCompιIso C).app S ≪≫
    eqToIso (HomotopyCategory.quotient_obj_singleFunctors_obj C 0 X) ≪≫
    ((HomotopyCategory.Plus.singleFunctorCompιIso C 0).app X).symm
  let e' := (HomotopyCategory.Plus.ι C).preimageIso e
  exact ⟨computesRightDerived_of_iso F e', computesRightDerived_of_iso F e'.symm⟩

omit [PreservesFiniteLimits F] in
/-- Ordinary positive higher right derived functors vanish on objects
computing the genuine total right derived comparison. -/
theorem higher_isZero_of_rightDerivedAcyclic {X : C}
    (h : RightDerivedAcyclic F X) (n : ℕ) :
    IsZero ((F.rightDerived (n+1)).obj X) := by
  let S : CochainComplex.Plus C := ⟨(CochainComplex.singleFunctor C 0).obj X, 0, inferInstance⟩
  let _ : IsIso (F.rightDerivedFunctorPlusUnit.app S) :=
    (rightDerivedPlusUnit_isIso_iff_computes F S).2 ((singlePlusComputes_iff F X).2 h)
  let H := DerivedCategory.Plus.homologyFunctor D ((n : ℤ)+1)
  let e := (DerivedCategory.homologyFunctorFactors D ((n : ℤ)+1)).app
      (F.mapCochainComplexPlus.obj S).obj ≪≫
    (HomologicalComplex.homologyFunctor D (.up ℤ) ((n : ℤ)+1)).mapIso
      ((singleMapHomologicalComplex F (.up ℤ) 0).app X)
  have hz : IsZero (((CochainComplex.singleFunctor D 0).obj (F.obj X)).homology ((n : ℤ)+1)) :=
    (exactAt_single_obj _ _ _ _ (by omega)).isZero_homology
  have hs : IsZero (H.obj (F.rightDerivedFunctorPlus.obj
      ((DerivedCategory.Plus.singleFunctor C 0).obj X))) :=
    IsZero.of_iso hz ((H.mapIso (asIso (F.rightDerivedFunctorPlusUnit.app S))).symm ≪≫ e)
  exact IsZero.of_iso hs (derivedPlusHigherIso F (n+1) X).symm

omit [PreservesFiniteLimits F] in
private theorem rightDerivedAcyclic_of_mapped_resolution_quasiIso {X : C}
    (I : InjectiveResolution X)
    (h : QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map I.ι')) :
    RightDerivedAcyclic F X := by
  let S : CochainComplex.Plus C := ⟨(CochainComplex.singleFunctor C 0).obj X, 0, inferInstance⟩
  let L := (InjectiveObject.ι C).mapCochainComplexPlus.obj (ordinaryInjectiveResolutionPlus I)
  let f : S ⟶ L := ObjectProperty.homMk I.ι'
  let _ : IsIso (DerivedCategory.Plus.Q.map f) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso C) f (by
      change QuasiIso I.ι'; infer_instance)
  let _ : IsIso (DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map f)) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso D) _ (by
      exact h)
  let _ : IsIso (F.rightDerivedFunctorPlusUnit.app L) := inferInstance
  have hu : IsIso ((F.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q).map f ≫
      F.rightDerivedFunctorPlusUnit.app L) := by
    change IsIso (DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map f) ≫ _)
    infer_instance
  rw [F.rightDerivedFunctorPlusUnit.naturality f] at hu
  change IsIso (F.rightDerivedFunctorPlusUnit.app S ≫
    F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map f)) at hu
  have hS : IsIso (F.rightDerivedFunctorPlusUnit.app S) := (isIso_comp_right_iff _ _).1 hu
  exact (singlePlusComputes_iff F X).1 ((rightDerivedPlusUnit_isIso_iff_computes F S).1 hS)

/-- Detection of acyclicity for the genuine bounded-below derived
functor by vanishing of every positive ordinary higher right derived
functor. Left exactness is essential at degree zero. -/
theorem rightDerivedAcyclic_of_higher_isZero {X : C}
    (h : ∀ n : ℕ, IsZero ((F.rightDerived (n+1)).obj X)) :
    RightDerivedAcyclic F X := by
  let I := injectiveResolution X
  let e := ComplexShape.embeddingUpNat
  let _ : QuasiIso ((F.mapHomologicalComplex (.up ℕ)).map I.ι) :=
    mapInjectiveResolution_quasiIso_of_vanishing F I h
  let _ : QuasiIso (extendMap ((F.mapHomologicalComplex (.up ℕ)).map I.ι) e) := by
    rw [quasiIso_extendMap_iff]
    infer_instance
  have he : QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map (extendMap I.ι e) ≫
      (mapExtendNatIso F I.cocomplex).hom) := by
    rw [mapExtendNatIso_hom_naturality]
    infer_instance
  let _ : QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map (extendMap I.ι e)) :=
    (quasiIso_iff_comp_right _ _).1 he
  apply rightDerivedAcyclic_of_mapped_resolution_quasiIso F I
  dsimp [InjectiveResolution.ι', e]
  rw [Functor.map_comp]
  change QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map
    (extendSingleIso e X 0 0 (by rfl)).inv ≫
    (F.mapHomologicalComplex (.up ℤ)).map (extendMap I.ι e))
  infer_instance

theorem rightDerivedAcyclic_iff_higher_isZero (X : C) :
    RightDerivedAcyclic F X ↔ ∀ n : ℕ, IsZero ((F.rightDerived (n+1)).obj X) :=
  ⟨higher_isZero_of_rightDerivedAcyclic F, rightDerivedAcyclic_of_higher_isZero F⟩

end Total

end TruthMines.Core.CategoryTheory
