/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.CategoryTheory.DerivedFunctorConnectivity
public import Mathlib.Algebra.Homology.SpectralObject.FirstPage

/-! The actual hypercohomology spectral object attached to the native
Postnikov truncation tower and total right derived functor. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows
open CategoryTheory.Triangulated CategoryTheory.Abelian.SpectralObject
open DerivedCategory

namespace TruthMines.Core.CategoryTheory

universe u v u' v' w w'

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
variable {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory.{w'} D]
variable (F : C ⥤ D) [F.Additive] [EnoughInjectives C] (K : DerivedCategory.Plus C)

set_option backward.isDefEq.respectTransparency false

/-- The native integer-indexed Postnikov spectral object after applying
the actual total right derived functor and cohomology. -/
def derivedHypercohomologySpectralObject : Abelian.SpectralObject D EInt :=
  ((((DerivedCategory.Plus.TStructure.t (C := C)).spectralObject K).mapTriangulatedFunctor
    F.rightDerivedFunctorPlus).mapHomologicalFunctor (DerivedCategory.Plus.homologyFunctor D 0))

/-- The Postnikov spectral object is functorial in the bounded-below
derived object. This is a composite of the existing native functors,
so its interval maps and connecting maps are simultaneously natural. -/
def derivedHypercohomologySpectralObjectFunctor :
    DerivedCategory.Plus C ⥤ Abelian.SpectralObject D EInt :=
  (DerivedCategory.Plus.TStructure.t (C := C)).spectralObjectFunctor ⋙
    F.rightDerivedFunctorPlus.mapTriangulatedSpectralObject EInt ⋙
    Triangulated.SpectralObject.mapHomologicalFunctorFunctor
      (DerivedCategory.Plus.homologyFunctor D 0) EInt

theorem derivedHypercohomologySpectralObjectFunctor_obj :
    (derivedHypercohomologySpectralObjectFunctor F).obj K =
      derivedHypercohomologySpectralObject F K := rfl

/-- Definitionally, the interval objects are the cohomologies of the
derived functor on the actual truncation interval. -/
theorem derivedHypercohomologyInterval_lower_zero (m n : ℤ) [K.IsGE m]
    (a b : EInt) (hab : a ≤ b) (h : b ≤ (m : EInt)) :
    IsZero (((derivedHypercohomologySpectralObject F K).H n).obj (mk₁ (homOfLE hab))) := by
  let S := DerivedCategory.Plus.TStructure.t (C := C)
  have h₀ : IsZero ((S.eTruncLT.obj b).obj K) := S.isZero_eTruncLT_obj_obj K m b h
  have h₁ := (S.eTruncGE.obj a).map_isZero h₀
  have h₂ := F.rightDerivedFunctorPlus.map_isZero h₁
  exact (DerivedCategory.Plus.homologyFunctor D n).map_isZero h₂

/-- Connectivity of the actual right derived functor kills the spectral
intervals whose left endpoint is strictly past the cohomological degree. -/
theorem derivedHypercohomologyInterval_upper_zero (n : ℤ)
    (a b : EInt) (hab : a ≤ b) (h : ((n+1 : ℤ) : EInt) ≤ a) :
    IsZero (((derivedHypercohomologySpectralObject F K).H n).obj (mk₁ (homOfLE hab))) := by
  let S := DerivedCategory.Plus.TStructure.t (C := C)
  let L := (S.eTruncGE.obj a).obj ((S.eTruncLT.obj b).obj K)
  let _ : L.IsGE (n+1) := S.isGE_eTruncGE_obj_obj (n+1) a h _
  let _ : (F.rightDerivedFunctorPlus.obj L).IsGE (n+1) :=
    rightDerivedPlus_isGE F L (n+1)
  exact DerivedCategory.Plus.isZero_homology_of_isGE (F.rightDerivedFunctorPlus.obj L) (n+1)
    n (by omega)

/-- The first-quadrant specialization is available for every connective
object, with no condition on its upper cohomological bound. -/
instance derivedHypercohomologyFirstQuadrant [K.IsGE 0] :
    (derivedHypercohomologySpectralObject F K).IsFirstQuadrant where
  isZero₁ a b hab h n := derivedHypercohomologyInterval_lower_zero F K 0 n a b hab h
  isZero₂ a b hab n h := derivedHypercohomologyInterval_upper_zero F K n a b hab (by
    induction a using WithBotTop.rec with
    | bot => simp at h
    | top => exact le_top
    | coe a =>
      simp only [WithBotTop.coe_lt_coe] at h
      exact WithBotTop.coe_le_coe.mpr (by omega))

/-- The degree-n abutment is the cohomology of the actual total
right derived functor, not a separate choice of abutment. -/
def derivedHypercohomologyAbutmentIso (n : ℤ) :
    ((derivedHypercohomologySpectralObject F K).H n).obj (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤))) ≅
      (DerivedCategory.Plus.homologyFunctor D n).obj (F.rightDerivedFunctorPlus.obj K) :=
  Iso.refl _

/-- The shift calculation for the single-degree embedding reduces
degree p+q at placement q to degree p at placement zero. -/
def derivedPlusSingleShiftIso (A : C) (p q : ℤ) :
    (DerivedCategory.Plus.homologyFunctor D (p+q)).obj
      (F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor C q).obj A)) ≅
    derivedPlusHigher F p A := by
  let e := ((DerivedCategory.Plus.singleFunctors C).shiftIso (-q) q 0 (by omega)).app A
  let G := F.rightDerivedFunctorPlus
  let H := DerivedCategory.Plus.homologyFunctor D 0
  exact (DerivedCategory.Plus.homologyFunctor D (p+q)).mapIso (G.mapIso e.symm ≪≫
    (G.commShiftIso (-q)).app _) ≪≫
    (H.shiftIso (-q) (p+q) p (by omega)).app _

/-- The initial native E₂ term is the ordinary total derived functor on
the cohomology of K, computed by the canonical truncation and shift. -/
def derivedHypercohomologyE₂Iso (p q : ℤ) :
    ((derivedHypercohomologySpectralObject F K).E₂SpectralSequence.page 2).X (p,q) ≅
      derivedPlusHigher F p ((DerivedCategory.Plus.homologyFunctor C q).obj K) := by
  let S := DerivedCategory.Plus.TStructure.t (C := C)
  let Y := derivedHypercohomologySpectralObject F K
  let n := p+q
  let e := Y.spectralSequenceFirstPageXIso coreE₂Cohomological (p,q)
    (q : EInt) ((q+1 : ℤ) : EInt) rfl rfl n rfl
  let e' := (S.truncGELTIsoLTGE q (q+1)).app K
  exact e ≪≫ (DerivedCategory.Plus.homologyFunctor D n).mapIso
    (F.rightDerivedFunctorPlus.mapIso (e' ≪≫ derivedPostnikovPieceIso K q)) ≪≫
      derivedPlusSingleShiftIso F _ p q

end TruthMines.Core.CategoryTheory
