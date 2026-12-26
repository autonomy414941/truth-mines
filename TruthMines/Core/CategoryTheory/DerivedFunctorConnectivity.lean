/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.CategoryTheory.Triangulated.TStructure.SpectralObject

/-! Connectivity and the single-degree Postnikov piece for the native
bounded-below derived functor, used in the hypercohomology spectral
sequence. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Triangulated
open DerivedCategory

namespace TruthMines.Core.CategoryTheory

universe u v u' v' w w'

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
variable {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory.{w'} D]

set_option backward.isDefEq.respectTransparency false

section

variable (F : C ⥤ D) [F.Additive] [EnoughInjectives C]

/-- The actual total right derived functor preserves lower cohomological
bounds: use the native injective resolution in the same degrees. -/
theorem rightDerivedPlus_isGE (K : DerivedCategory.Plus C) (n : ℤ) [K.IsGE n] :
    (F.rightDerivedFunctorPlus.obj K).IsGE n := by
  obtain ⟨L, hL, ⟨e⟩⟩ := K.exists_injective_nonempty_iso n
  let _ := hL
  let M := (InjectiveObject.ι C).mapCochainComplexPlus.obj L
  have hM : M.obj.IsStrictlyGE n := by
    change CochainComplex.IsStrictlyGE
      (((InjectiveObject.ι C).mapHomologicalComplex (.up ℤ)).obj L.obj) n
    infer_instance
  let _ := hM
  let e' := (asIso (F.rightDerivedFunctorPlusUnit.app M)).symm
  let e'' := (F.rightDerivedFunctorPlus.mapIso e).symm ≪≫ e'
  let _ : ((F.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q).obj M).IsGE n := by
    rw [← DerivedCategory.Plus.isGE_ι_obj_iff]
    change (DerivedCategory.Q.obj ((F.mapHomologicalComplex (.up ℤ)).obj M.obj)).IsGE n
    let _ : CochainComplex.IsStrictlyGE ((F.mapHomologicalComplex (.up ℤ)).obj M.obj) n := by
      infer_instance
    infer_instance
  exact (DerivedCategory.Plus.TStructure.t (C := D)).isGE_of_iso e''.symm n

/-- In degree n, the ordinary higher right derived object is the
cohomology of the actual total derived functor on the degree-zero
embedding. -/
abbrev derivedPlusHigher (n : ℤ) (A : C) : D :=
  (DerivedCategory.Plus.homologyFunctor D n).obj
    (F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor C 0).obj A))

end

section

variable (K : DerivedCategory.Plus C) (q : ℤ)

local notation "t" => (DerivedCategory.Plus.TStructure.t (C := C))

/-- The actual Postnikov interval, in the native t-structure on
the bounded-below derived category. -/
abbrev derivedPostnikovPiece : DerivedCategory.Plus C :=
  ((DerivedCategory.Plus.TStructure.t (C := C)).truncLTGE q (q+1)).obj K

instance derivedPostnikovPiece_isGE : (derivedPostnikovPiece K q).IsGE q := by
  dsimp [derivedPostnikovPiece]
  infer_instance

instance derivedPostnikovPiece_isLE : (derivedPostnikovPiece K q).IsLE q := by
  dsimp [derivedPostnikovPiece]
  infer_instance

/-- A genuine complex concentrated in one cohomological degree is the
single complex on its actual homology in that degree. -/
def derivedConcentratedIso [K.IsGE q] [K.IsLE q] :
    K ≅ (DerivedCategory.Plus.singleFunctor C q).obj
      ((DerivedCategory.Plus.homologyFunctor C q).obj K) := by
  let _ : K.obj.IsGE q := (DerivedCategory.Plus.isGE_ι_obj_iff K q).mpr inferInstance
  let _ : K.obj.IsLE q := (DerivedCategory.Plus.isLE_ι_obj_iff K q).mpr inferInstance
  let h := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE K.obj q
  let A := Classical.choose h
  let e := Classical.choice (Classical.choose_spec h)
  let f : K ≅ (DerivedCategory.Plus.singleFunctor C q).obj A :=
    DerivedCategory.Plus.ι.preimageIso e
  let eH := (DerivedCategory.homologyFunctor C q).mapIso e ≪≫
    (DerivedCategory.singleFunctorCompHomologyFunctorIso C q).app A
  exact f ≪≫ (DerivedCategory.Plus.singleFunctor C q).mapIso eH.symm

/-- The lower truncation map induces the actual homology isomorphism
in all degrees at least the truncation degree. -/
def derivedTruncGEHomologyIso (n : ℤ) (h : q ≤ n) :
    (DerivedCategory.Plus.homologyFunctor C n).obj K ≅
      (DerivedCategory.Plus.homologyFunctor C n).obj
        (((DerivedCategory.Plus.TStructure.t (C := C)).truncGE q).obj K) := by
  let S := DerivedCategory.Plus.TStructure.t (C := C)
  let T := (S.triangleLTGE q).obj K
  let H := DerivedCategory.Plus.homologyFunctor C 0
  have hT := S.triangleLTGE_distinguished q K
  let _ : T.obj₁.IsLE (q-1) := by dsimp [T,S]; infer_instance
  have z₁ := DerivedCategory.Plus.isZero_homology_of_isLE T.obj₁ (q-1) n (by omega)
  have z₂ := DerivedCategory.Plus.isZero_homology_of_isLE T.obj₁ (q-1) (n+1) (by omega)
  let _ : Mono ((H.shift n).map T.mor₂) :=
    (H.homologySequence_mono_shift_map_mor₂_iff T hT n).2 (z₁.eq_of_src _ _)
  let _ : Epi ((H.shift n).map T.mor₂) :=
    (H.homologySequence_epi_shift_map_mor₂_iff T hT n (n+1) rfl).2 (z₂.eq_of_tgt _ _)
  let _ : IsIso ((H.shift n).map T.mor₂) := isIso_of_mono_of_epi _
  exact asIso ((H.shift n).map T.mor₂)

/-- The upper truncation inclusion induces the actual homology
isomorphism in all degrees strictly below the truncation degree. -/
def derivedTruncLTHomologyIso (n : ℤ) (h : n < q) :
    (DerivedCategory.Plus.homologyFunctor C n).obj
        (((DerivedCategory.Plus.TStructure.t (C := C)).truncLT q).obj K) ≅
      (DerivedCategory.Plus.homologyFunctor C n).obj K := by
  let S := DerivedCategory.Plus.TStructure.t (C := C)
  let T := (S.triangleLTGE q).obj K
  let H := DerivedCategory.Plus.homologyFunctor C 0
  have hT := S.triangleLTGE_distinguished q K
  let _ : T.obj₃.IsGE q := by dsimp [T,S]; infer_instance
  have z₁ := DerivedCategory.Plus.isZero_homology_of_isGE T.obj₃ q (n-1) (by omega)
  have z₂ := DerivedCategory.Plus.isZero_homology_of_isGE T.obj₃ q n h
  let _ : Mono ((H.shift n).map T.mor₁) :=
    (H.homologySequence_mono_shift_map_mor₁_iff T hT (n-1) n (by omega)).2 (z₁.eq_of_src _ _)
  let _ : Epi ((H.shift n).map T.mor₁) :=
    (H.homologySequence_epi_shift_map_mor₁_iff T hT n).2 (z₂.eq_of_tgt _ _)
  let _ : IsIso ((H.shift n).map T.mor₁) := isIso_of_mono_of_epi _
  exact asIso ((H.shift n).map T.mor₁)

/-- The genuine Postnikov piece in degree q has homology H^q(K),
and no other degree. This is its identification with the
degree-q embedding of that homology. -/
def derivedPostnikovPieceIso :
    derivedPostnikovPiece K q ≅ (DerivedCategory.Plus.singleFunctor C q).obj
      ((DerivedCategory.Plus.homologyFunctor C q).obj K) :=
  derivedConcentratedIso (derivedPostnikovPiece K q) q ≪≫
    (DerivedCategory.Plus.singleFunctor C q).mapIso
      (derivedTruncLTHomologyIso
        (((DerivedCategory.Plus.TStructure.t (C := C)).truncGE q).obj K)
        (q+1) q (by omega) ≪≫ (derivedTruncGEHomologyIso K q q le_rfl).symm)

end

end TruthMines.Core.CategoryTheory
