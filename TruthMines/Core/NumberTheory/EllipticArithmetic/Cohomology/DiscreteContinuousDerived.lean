/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.DiscreteContinuousCoinductionTwist
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.NativeContinuousLongExact
public import TruthMines.Core.CategoryTheory.DerivedPlusHigherNaturality

/-!
# Continuous cohomology is the right derived functor of invariants

For a compact locally compact topological group and a discrete
continuous integral representation, the genuine continuous homogeneous
cochains compute the total bounded-below right derived invariants and
all of its higher right derived functors. The compactness condition is
automatic for a profinite group. See J. S. Milne, *Class Field Theory*,
Chapter II, §4, p. 87, "The Cohomology of Profinite Groups".
-/

@[expose] public noncomputable section

open CategoryTheory Limits HomologicalComplex DerivedCategory TopRep ContRepresentation
open _root_.ContinuousCohomology
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology
open TruthMines.Core.NumberTheory.PadicHodge
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
open TruthMines.Core.CategoryTheory

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [LocallyCompactSpace G]

set_option backward.isDefEq.respectTransparency false

local instance continuousRepDerivedForComparison : HasDerivedCategory (DiscreteContinuousRep G) :=
  HasDerivedCategory.standard _
local instance continuousCoeffDerivedForComparison : HasDerivedCategory (ModuleCat.{0} ℤ) :=
  HasDerivedCategory.standard _

local notation "e" => ComplexShape.embeddingUpNat

/-- The actual nonnegative resolution is embedded in the category of
bounded-below integer cochain complexes by extension by zero. -/
abbrev discreteContinuousResolutionPlus (A : DiscreteContinuousRep G) :
    CochainComplex.Plus (DiscreteContinuousRep G) :=
  ⟨(discreteContinuousResolution G A).extend e, 0, inferInstance⟩

/-- The genuine augmented resolution on integer cochain complexes. -/
def discreteContinuousResolutionPlusι (A : DiscreteContinuousRep G) :
    boundedSingleZero A ⟶ discreteContinuousResolutionPlus G A :=
  ObjectProperty.homMk ((extendSingleIso e A 0 0 (by simp)).inv ≫
    extendMap (discreteContinuousResolutionι G A) e)

instance discreteContinuousResolutionPlusι_quasiIso (A : DiscreteContinuousRep G) :
    QuasiIso (discreteContinuousResolutionPlusι G A).hom := by
  dsimp [discreteContinuousResolutionPlusι]
  letI : QuasiIso (extendMap (discreteContinuousResolutionι G A) e) := by
    rw [quasiIso_extendMap_iff]
    infer_instance
  infer_instance

/-- Every integer degree of this actual complex is derived-invariant
acyclic, including the zero objects in negative degrees. -/
theorem discreteContinuousResolutionPlusAcyclic (A : DiscreteContinuousRep G) (j : ℤ) :
    RightDerivedAcyclic (discreteContinuousInvariants G)
      ((discreteContinuousResolutionPlus G A).obj.X j) := by
  by_cases h : 0 ≤ j
  · exact rightDerivedAcyclic_of_iso (discreteContinuousInvariants G)
      ((discreteContinuousResolution G A).extendXIso e (Int.toNat_of_nonneg h)).symm
      (discreteContinuousResolutionAcyclic G A j.toNat)
  · exact rightDerivedAcyclic_of_isZero (discreteContinuousInvariants G)
      ((discreteContinuousResolution G A).isZero_extend_X e j (by
        intro i
        change (i : ℤ) ≠ j
        omega))

/-- Taking native algebraic invariants of the actual smooth homogeneous
resolution is precisely the already existing continuous cochain
complex. No alternative group cohomology construction is imposed. -/
def discreteContinuousResolutionInvariantsIso (A : DiscreteContinuousRep G) :
    ((discreteContinuousInvariants G).mapHomologicalComplex (.up ℕ)).obj
        (discreteContinuousResolution G A) ≅ nativeDiscreteCochains A.obj := by
  refine HomologicalComplex.Hom.isoOfComponents (fun n => Iso.refl _) ?_
  intro i j hij
  obtain rfl : j = i + 1 := hij.symm
  simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
  change (nativeDiscreteCochains A.obj).d i (i+1) = _
  have h : (nativeDiscreteCochains A.obj).d i (i+1) =
      (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map
        ((TopRep.invariantsFunctor ℤ G).map (TopRep.d (discreteTopRep A.obj) (i+1))) := by
    change (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map
      ((homogeneousCochains (discreteTopRep A.obj)).d i (i+1)) = _
    rw [homogeneousCochains.d_eq]
  rw [h, Functor.mapHomologicalComplex_obj_d, discreteContinuousResolution_d]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rfl

/-- The total bounded-below derived invariants on a single object
are represented by its actual native continuous cochains. -/
def discreteContinuousDerivedInvariantsPlusIso (A : DiscreteContinuousRep G) :
    (discreteContinuousInvariants G).rightDerivedFunctorPlus.obj
        ((DerivedCategory.Plus.singleFunctor (DiscreteContinuousRep G) 0).obj A) ≅
      DerivedCategory.Plus.Q.obj
        (⟨(nativeDiscreteCochains A.obj).extend e, 0, inferInstance⟩ :
          CochainComplex.Plus (ModuleCat.{0} ℤ)) := by
  let F := discreteContinuousInvariants G
  let K := discreteContinuousResolution G A
  let x := mapExtendNatIso F K ≪≫
    (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} ℤ)).mapIso (discreteContinuousResolutionInvariantsIso G A)
  exact acyclicResolutionPlusIso F (discreteContinuousResolutionPlus G A)
      (discreteContinuousResolutionPlusι G A) (discreteContinuousResolutionPlusAcyclic G A) ≪≫
    DerivedCategory.Plus.Q.mapIso (ObjectProperty.isoMk _ x)

/-- Milne, *Class Field Theory*, Ch. II §4: every higher right
derived invariants group is the genuine native continuous cohomology
group, with its topology forgotten. -/
def discreteContinuousRightDerivedIso (A : DiscreteContinuousRep G) (n : ℕ) :
    ((discreteContinuousInvariants G).rightDerived n).obj A ≅
      (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).obj
        (continuousCohomology n (discreteTopRep A.obj)) := by
  let F := discreteContinuousInvariants G
  let K := (nativeDiscreteCochains A.obj).extend e
  exact (derivedPlusHigherIso F n A).symm ≪≫
    (DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} ℤ) (n : ℤ)).mapIso
      (discreteContinuousDerivedInvariantsPlusIso G A) ≪≫
    (DerivedCategory.homologyFunctorFactors (ModuleCat.{0} ℤ) (n : ℤ)).app K ≪≫
    (nativeDiscreteCochains A.obj).extendHomologyIso e
      (rfl : ComplexShape.embeddingUpNat.f n = (n : ℤ)) ≪≫
    (nativeDiscreteHomologyEquiv A.obj n).symm.toModuleIso

/-- Natural coefficient maps respect the true augmentation of the
homogeneous resolution. -/
theorem discreteContinuousResolutionι_natural {A B : DiscreteContinuousRep G} (f : A ⟶ B) :
    discreteContinuousResolutionι G A ≫ discreteContinuousResolutionHom G f =
      (CochainComplex.single₀ (DiscreteContinuousRep G)).map f ≫ discreteContinuousResolutionι G B := by
  apply HomologicalComplex.from_single_hom_ext
  simp only [HomologicalComplex.comp_f, discreteContinuousResolutionι,
    CochainComplex.fromSingle₀Equiv_symm_apply_f_zero, CochainComplex.single₀_map_f_zero]
  exact (discreteContinuousResolutionMap_comm G f 0).symm

/-- The actual morphism of integer-indexed homogeneous resolutions. -/
def discreteContinuousResolutionPlusHom {A B : DiscreteContinuousRep G} (f : A ⟶ B) :
    discreteContinuousResolutionPlus G A ⟶ discreteContinuousResolutionPlus G B :=
  ObjectProperty.homMk (extendMap (discreteContinuousResolutionHom G f) e)

/-- Naturality remains true after the extension by zero. -/
theorem discreteContinuousResolutionPlusι_natural {A B : DiscreteContinuousRep G} (f : A ⟶ B) :
    discreteContinuousResolutionPlusι G A ≫ discreteContinuousResolutionPlusHom G f =
      boundedSingleZeroMap f ≫ discreteContinuousResolutionPlusι G B := by
  apply ObjectProperty.hom_ext
  apply HomologicalComplex.from_single_hom_ext
  have h := congrArg (fun m => m.f 0) (discreteContinuousResolutionι_natural G f)
  simp only [HomologicalComplex.comp_f, CochainComplex.single₀_map_f_zero] at h
  simp [discreteContinuousResolutionPlusι, discreteContinuousResolutionPlusHom,
    boundedSingleZeroMap, extendMap_f _ e (i := 0) (i' := 0) rfl,
    extendSingleIso_inv_f, CochainComplex.singleFunctor, HomologicalComplex.single,
    HomologicalComplex.singleObjXSelf, HomologicalComplex.singleObjXIsoOfEq]
  erw [Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc, reassoc_of% h]

/-- The invariant-complex comparison is natural with respect to the
actual continuous cochain map on coefficients. -/
theorem discreteContinuousResolutionInvariantsIso_natural {A B : DiscreteContinuousRep G}
    (f : A ⟶ B) :
    ((discreteContinuousInvariants G).mapHomologicalComplex (.up ℕ)).map
      (discreteContinuousResolutionHom G f) ≫
        (discreteContinuousResolutionInvariantsIso G B).hom =
    (discreteContinuousResolutionInvariantsIso G A).hom ≫ nativeDiscreteCochainMap f.hom := by
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rfl

/-- The actual existing native cochain functor, extended by zero
and lifted to the bounded-below category. -/
abbrev discreteContinuousNativePlusFunctor :
    DiscreteContinuousRep G ⥤ CochainComplex.Plus (ModuleCat.{0} ℤ) :=
  (CochainComplex.plus (ModuleCat.{0} ℤ)).lift
    (discreteContinuousInclusion G ⋙ nativeDiscreteCochainsFunctor (k := ℤ) (G := G) ⋙
      ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} ℤ))
    (fun A => ⟨(0 : ℤ), by
      change CochainComplex.IsStrictlyGE ((nativeDiscreteCochains A.obj).extend e) 0
      infer_instance⟩)

/-- The canonical total derived comparison is natural in the
coefficient module, with the actual continuous cochain morphisms. -/
theorem discreteContinuousDerivedInvariantsPlusIso_hom_naturality
    {A B : DiscreteContinuousRep G} (f : A ⟶ B) :
    (DerivedCategory.Plus.singleFunctor (DiscreteContinuousRep G) 0 ⋙
      (discreteContinuousInvariants G).rightDerivedFunctorPlus).map f ≫
        (discreteContinuousDerivedInvariantsPlusIso G B).hom =
      (discreteContinuousDerivedInvariantsPlusIso G A).hom ≫
        (discreteContinuousNativePlusFunctor G ⋙ DerivedCategory.Plus.Q).map f := by
  let F := discreteContinuousInvariants G
  let K := discreteContinuousResolutionPlus G A
  let L := discreteContinuousResolutionPlus G B
  let φ := discreteContinuousResolutionPlusHom G f
  let xA := mapExtendNatIso F (discreteContinuousResolution G A) ≪≫
    (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} ℤ)).mapIso
      (discreteContinuousResolutionInvariantsIso G A)
  let xB := mapExtendNatIso F (discreteContinuousResolution G B) ≪≫
    (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} ℤ)).mapIso
      (discreteContinuousResolutionInvariantsIso G B)
  have h₁ := acyclicResolutionPlusIso_natural F K L
    (discreteContinuousResolutionPlusι G A) (discreteContinuousResolutionPlusι G B)
    (discreteContinuousResolutionPlusAcyclic G A) (discreteContinuousResolutionPlusAcyclic G B)
    f φ (discreteContinuousResolutionPlusι_natural G f)
  let vA : F.mapCochainComplexPlus.obj K ⟶ (discreteContinuousNativePlusFunctor G).obj A :=
    ObjectProperty.homMk xA.hom
  let vB : F.mapCochainComplexPlus.obj L ⟶ (discreteContinuousNativePlusFunctor G).obj B :=
    ObjectProperty.homMk xB.hom
  have h₂ : F.mapCochainComplexPlus.map φ ≫ vB =
      vA ≫ (discreteContinuousNativePlusFunctor G).map f := by
    apply ObjectProperty.hom_ext
    change (F.mapHomologicalComplex (.up ℤ)).map (extendMap (discreteContinuousResolutionHom G f) e) ≫
      xB.hom = xA.hom ≫ extendMap (nativeDiscreteCochainMap f.hom) e
    simp only [xA, xB, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
    rw [reassoc_of% (mapExtendNatIso_hom_naturality F (discreteContinuousResolutionHom G f))]
    change (mapExtendNatIso F (discreteContinuousResolution G A)).hom ≫
      extendMap ((F.mapHomologicalComplex (.up ℕ)).map (discreteContinuousResolutionHom G f)) e ≫
        extendMap (discreteContinuousResolutionInvariantsIso G B).hom e =
      (mapExtendNatIso F (discreteContinuousResolution G A)).hom ≫
        extendMap (discreteContinuousResolutionInvariantsIso G A).hom e ≫
        extendMap (nativeDiscreteCochainMap f.hom) e
    rw [← extendMap_comp, ← extendMap_comp, discreteContinuousResolutionInvariantsIso_natural G f]
  simp only [discreteContinuousDerivedInvariantsPlusIso, Iso.trans_hom, Functor.mapIso_hom,
    Category.assoc, Functor.comp_map]
  erw [reassoc_of% h₁, ← Functor.map_comp, h₂, Functor.map_comp, Category.assoc]

/-- Milne's derived invariants comparison, in functorial form at the
level of the genuine bounded-below derived category. -/
def discreteContinuousDerivedInvariantsNaturalPlusIso :
    DerivedCategory.Plus.singleFunctor (DiscreteContinuousRep G) 0 ⋙
      (discreteContinuousInvariants G).rightDerivedFunctorPlus ≅
    discreteContinuousNativePlusFunctor G ⋙ DerivedCategory.Plus.Q :=
  NatIso.ofComponents (discreteContinuousDerivedInvariantsPlusIso G)
    (fun f => discreteContinuousDerivedInvariantsPlusIso_hom_naturality G f)

/-- The ordinary higher right derived functors agree naturally
with native continuous cohomology in every degree. The map on the
right is Mathlib's actual continuous cohomology map on coefficients. -/
theorem discreteContinuousRightDerivedIso_hom_naturality
    {A B : DiscreteContinuousRep G} (f : A ⟶ B) (n : ℕ) :
    ((discreteContinuousInvariants G).rightDerived n).map f ≫
      (discreteContinuousRightDerivedIso G B n).hom =
    (discreteContinuousRightDerivedIso G A n).hom ≫
      (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map
        (_root_.ContinuousCohomology.map (ContinuousMonoidHom.id G)
          (discreteTopHom (f := MonoidHom.id G) f.hom) n) := by
  let F := discreteContinuousInvariants G
  let H := DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} ℤ) (n : ℤ)
  let R := DerivedCategory.Plus.singleFunctor (DiscreteContinuousRep G) 0 ⋙ F.rightDerivedFunctorPlus ⋙ H
  let ψ := nativeDiscreteCochainMap f.hom
  have h₁ : (F.rightDerived n).map f ≫ (derivedPlusHigherIso F n B).inv =
      (derivedPlusHigherIso F n A).inv ≫ R.map f := by
    apply (cancel_mono (derivedPlusHigherIso F n B).hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc,
      derivedPlusHigherIso_hom_naturality F f n, Iso.inv_hom_id_assoc]
  have h₂ := congrArg H.map (discreteContinuousDerivedInvariantsPlusIso_hom_naturality G f)
  simp only [Functor.map_comp, Functor.comp_map] at h₂
  have h₃ := (DerivedCategory.homologyFunctorFactors (ModuleCat.{0} ℤ) (n : ℤ)).hom.naturality
    (extendMap ψ e)
  have h₄ := extendHomologyIso_hom_naturality ψ e
    (rfl : ComplexShape.embeddingUpNat.f n = (n : ℤ))
  have h₅ : homologyMap ψ n ≫ (nativeDiscreteHomologyEquiv B.obj n).symm.toModuleIso.hom =
      (nativeDiscreteHomologyEquiv A.obj n).symm.toModuleIso.hom ≫
        (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map
          (_root_.ContinuousCohomology.map (ContinuousMonoidHom.id G)
            (discreteTopHom (f := MonoidHom.id G) f.hom) n) := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (nativeDiscreteHomologyEquiv B.obj n).symm (homologyMap ψ n x) =
      nativeDiscreteCohomologyMap f.hom n ((nativeDiscreteHomologyEquiv A.obj n).symm x)
    apply (nativeDiscreteHomologyEquiv B.obj n).injective
    rw [LinearEquiv.apply_symm_apply, nativeDiscreteHomologyEquiv_natural,
      LinearEquiv.apply_symm_apply]
  simp only [discreteContinuousRightDerivedIso, Iso.trans_hom, Functor.mapIso_hom,
    Iso.symm_hom, Category.assoc]
  erw [reassoc_of% h₁, reassoc_of% h₂, reassoc_of% h₃, reassoc_of% h₄, h₅]
  try rfl

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
