module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FieldGaloisSheafResolution

/-!
# The augmentation of the genuine étale acyclic resolution

The initial coefficient sheaf identifies with the kernel of the first
differential, since this is true of the actual native continuous
resolution and the geometric stalk detects exactness and monomorphisms.
The identification commutes with every coefficient morphism.
-/

@[expose] public noncomputable section
open CategoryTheory Limits Opposite _root_.AlgebraicGeometry TopRep ContRepresentation HomologicalComplex

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives

universe u
variable (K Ω : Type u) [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]

local notation "G" => Ω ≃ₐ[K] Ω
local notation "D" => DiscreteGaloisModule K Ω
local notation "X₀" => Spec (CommRingCat.of K)
local notation "E" => fieldEtaleAbelianGaloisEquivalence K Ω
local notation "Ψ" => fieldEtalePoint K Ω

local instance : ((Ψ).sheafFiber (A := AddCommGrpCat.{u})).Faithful :=
  Functor.Faithful.of_iso (fieldGaloisStalkForgetIso K Ω)

/-- The actual first differential preceded by the degree-zero identification. -/
def fieldGaloisSheafAugmentation (M : D) :
    (E).inverse.obj M ⟶ (fieldGaloisSheafResolution K Ω M).X 0 :=
  (E).inverse.map ((fieldGaloisResolutionTermZeroIso K Ω M).inv ≫
    fieldGaloisResolutionD K Ω M 0)

theorem fieldGaloisSheafAugmentation_zero (M : D) :
    fieldGaloisSheafAugmentation K Ω M ≫ (fieldGaloisSheafResolution K Ω M).d 0 1 = 0 := by
  rw [fieldGaloisSheafResolution_d]
  change (E).inverse.map ((fieldGaloisResolutionTermZeroIso K Ω M).inv ≫
      fieldGaloisResolutionD K Ω M 0) ≫ (E).inverse.map (fieldGaloisResolutionD K Ω M 1) = 0
  rw [← Functor.map_comp, Category.assoc,
    fieldGaloisResolutionD_comp, comp_zero, Functor.map_zero]

set_option backward.isDefEq.respectTransparency false in
/-- The augmentation and first differential form an exact sequence, with monic augmentation. -/
theorem fieldGaloisSheafAugmentation_exact_mono (M : D) :
    (ShortComplex.mk (fieldGaloisSheafAugmentation K Ω M)
      ((fieldGaloisSheafResolution K Ω M).d 0 1)
      (fieldGaloisSheafAugmentation_zero K Ω M)).Exact ∧
      Mono (fieldGaloisSheafAugmentation K Ω M) := by
  let R := fieldGaloisSheafResolution K Ω M
  let T := ShortComplex.mk (fieldGaloisSheafAugmentation K Ω M) (R.d 0 1)
    (fieldGaloisSheafAugmentation_zero K Ω M)
  let P := (Ψ).sheafFiber (A := AddCommGrpCat.{u})
  let F := fieldGaloisForgetAb K Ω
  let U := ShortComplex.mk (F.map (fieldGaloisResolutionD K Ω M 0))
    (F.map (fieldGaloisResolutionD K Ω M 1)) (by
      rw [← Functor.map_comp, fieldGaloisResolutionD_comp, Functor.map_zero])
  let e := fieldGaloisInverseStalkIso K Ω
  let z := fieldGaloisResolutionTermZeroIso K Ω M
  have hU : U.Exact := U.ab_exact_iff.2 (by
    intro a ha
    exact (native_resolution_exact (fieldGaloisTopRep K Ω M) 0 a).1 ha)
  let : Mono U.f := (AddCommGrpCat.mono_iff_injective _).2
    (native_resolution_augmentation_injective (fieldGaloisTopRep K Ω M))
  let i : T.map P ≅ U := ShortComplex.isoMk
    (e.app M ≪≫ F.mapIso z.symm)
    (e.app (fieldGaloisResolutionTerm K Ω M 1))
    (e.app (fieldGaloisResolutionTerm K Ω M 2))
    (by
      change (e.app M).hom ≫ F.map z.inv ≫ F.map (fieldGaloisResolutionD K Ω M 0) =
        P.map (fieldGaloisSheafAugmentation K Ω M) ≫ _
      rw [← Functor.map_comp]
      exact (e.hom.naturality (z.inv ≫ fieldGaloisResolutionD K Ω M 0)).symm)
    (by
      change (e.app (fieldGaloisResolutionTerm K Ω M 1)).hom ≫
        F.map (fieldGaloisResolutionD K Ω M 1) =
        P.map ((fieldGaloisSheafResolution K Ω M).d 0 1) ≫
          (e.app (fieldGaloisResolutionTerm K Ω M 2)).hom
      rw [fieldGaloisSheafResolution_d]
      exact (e.hom.naturality (fieldGaloisResolutionD K Ω M 1)).symm)
  obtain ⟨hExact,hMono⟩ := (ShortComplex.exact_and_mono_f_iff_of_iso i).2 ⟨hU,inferInstance⟩
  exact ⟨(T.exact_map_iff_of_faithful P).1 hExact, P.mono_of_mono_map hMono⟩

/-- The initial coefficient sheaf is the initial cycle object of the resolution. -/
def fieldGaloisSheafAugmentationIso (M : D) :
    (E).inverse.obj M ≅ (fieldGaloisSheafResolution K Ω M).cycles 0 := by
  let R := fieldGaloisSheafResolution K Ω M
  let T := ShortComplex.mk (fieldGaloisSheafAugmentation K Ω M) (R.d 0 1)
    (fieldGaloisSheafAugmentation_zero K Ω M)
  letI : Mono T.f := (fieldGaloisSheafAugmentation_exact_mono K Ω M).2
  exact IsLimit.conePointUniqueUpToIso
    ((fieldGaloisSheafAugmentation_exact_mono K Ω M).1.fIsKernel)
    (R.cyclesIsKernel (i := 0) (j := 1) (by simp [CochainComplex.next]))

@[reassoc]
theorem fieldGaloisSheafAugmentationIso_hom_i (M : D) :
    (fieldGaloisSheafAugmentationIso K Ω M).hom ≫
      (fieldGaloisSheafResolution K Ω M).iCycles 0 =
      fieldGaloisSheafAugmentation K Ω M := by
  -- This is the defining kernel isomorphism.
  unfold fieldGaloisSheafAugmentationIso
  exact IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero

theorem fieldGaloisSheafAugmentation_natural {M N : D} (f : M ⟶ N) :
    (E).inverse.map f ≫ fieldGaloisSheafAugmentation K Ω N =
      fieldGaloisSheafAugmentation K Ω M ≫ (fieldGaloisSheafResolutionMap K Ω f).f 0 := by
  let zM := fieldGaloisResolutionTermZeroIso K Ω M
  let zN := fieldGaloisResolutionTermZeroIso K Ω N
  have he : f ≫ zN.inv = zM.inv ≫ fieldGaloisResolutionMap K Ω f 0 := by
    apply ObjectProperty.hom_ext
    ext x
    rfl
  have h : f ≫ (zN.inv ≫ fieldGaloisResolutionD K Ω N 0) =
      (zM.inv ≫ fieldGaloisResolutionD K Ω M 0) ≫ fieldGaloisResolutionMap K Ω f 1 := by
    calc
      _ = (f ≫ zN.inv) ≫ fieldGaloisResolutionD K Ω N 0 := (Category.assoc _ _ _).symm
      _ = (zM.inv ≫ fieldGaloisResolutionMap K Ω f 0) ≫ fieldGaloisResolutionD K Ω N 0 := by rw [he]
      _ = zM.inv ≫ (fieldGaloisResolutionMap K Ω f 0 ≫ fieldGaloisResolutionD K Ω N 0) :=
        Category.assoc _ _ _
      _ = zM.inv ≫ (fieldGaloisResolutionD K Ω M 0 ≫ fieldGaloisResolutionMap K Ω f 1) := by
        rw [fieldGaloisResolutionMap_comm]
      _ = _ := (Category.assoc _ _ _).symm
  change (E).inverse.map f ≫ (E).inverse.map (zN.inv ≫ fieldGaloisResolutionD K Ω N 0) =
    (E).inverse.map (zM.inv ≫ fieldGaloisResolutionD K Ω M 0) ≫
      (E).inverse.map (fieldGaloisResolutionMap K Ω f 1)
  simpa only [Functor.map_comp] using congrArg (E).inverse.map h

theorem fieldGaloisSheafAugmentationIso_natural {M N : D} (f : M ⟶ N) :
    (E).inverse.map f ≫ (fieldGaloisSheafAugmentationIso K Ω N).hom =
      (fieldGaloisSheafAugmentationIso K Ω M).hom ≫
        cyclesMap (fieldGaloisSheafResolutionMap K Ω f) 0 := by
  rw [← cancel_mono ((fieldGaloisSheafResolution K Ω N).iCycles 0),
    Category.assoc, fieldGaloisSheafAugmentationIso_hom_i, Category.assoc, cyclesMap_i,
    ← Category.assoc, fieldGaloisSheafAugmentationIso_hom_i, fieldGaloisSheafAugmentation_natural]

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
