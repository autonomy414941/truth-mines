/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.CategoryTheory.Triangulated.Functor

/-! Right acyclicity in the native bounded-below homotopy category,
defined by the canonical localization comparison and stable under
isomorphisms, shifts, and distinguished triangles. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace TruthMines.Core.CategoryTheory

universe u v u' v' w w'

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
variable {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory.{w'} D]
variable (F : C ⥤ D) [F.Additive] [EnoughInjectives C]

set_option backward.isDefEq.respectTransparency false

/-- A bounded-below homotopy object computes the actual right derived
functor if its canonical localization comparison is an isomorphism. -/
abbrev ComputesRightDerived (K : HomotopyCategory.Plus C) : Prop :=
  IsIso (F.rightDerivedFunctorPlusUnith.app K)

/-- The standard acyclicity condition for an object in degree zero,
using the genuine derived functor comparison. -/
abbrev RightDerivedAcyclic (X : C) : Prop :=
  ComputesRightDerived F ((HomotopyCategory.Plus.singleFunctor C 0).obj X)

theorem computesRightDerived_of_iso {K L : HomotopyCategory.Plus C} (e : K ≅ L)
    (h : ComputesRightDerived F K) : ComputesRightDerived F L := by
  let τ := F.rightDerivedFunctorPlusUnith
  let _ : IsIso (τ.app K) := h
  have hc : IsIso (((F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).map e.hom) ≫
      τ.app L) := by rw [τ.naturality e.hom]; infer_instance
  exact (isIso_comp_left_iff _ _).1 hc

theorem computesRightDerived_of_isZero {K : HomotopyCategory.Plus C} (h : IsZero K) :
    ComputesRightDerived F K := by
  have h₁ := (F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).map_isZero h
  have h₂ := (DerivedCategory.Plus.Qh ⋙ F.rightDerivedFunctorPlus).map_isZero h
  change IsIso (F.rightDerivedFunctorPlusUnith.app K)
  rw [h₁.eq_of_src (F.rightDerivedFunctorPlusUnith.app K) 0]
  exact (isIsoZero_iff_source_target_isZero _ _).2 ⟨h₁,h₂⟩

theorem computesRightDerived_shift (K : HomotopyCategory.Plus C) (n : ℤ)
    (h : ComputesRightDerived F K) : ComputesRightDerived F (K⟦n⟧) := by
  let τ := F.rightDerivedFunctorPlusUnith
  let A := F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh
  let B := DerivedCategory.Plus.Qh ⋙ F.rightDerivedFunctorPlus
  let _ : IsIso (τ.app K) := h
  have hc : IsIso (τ.app (K⟦n⟧) ≫ (B.commShiftIso n).hom.app K) := by
    rw [← NatTrans.shift_app_comm τ n K]
    infer_instance
  exact (isIso_comp_right_iff _ _).1 hc

theorem rightDerivedAcyclic_of_iso {X Y : C} (e : X ≅ Y)
    (h : RightDerivedAcyclic F X) : RightDerivedAcyclic F Y :=
  computesRightDerived_of_iso F ((HomotopyCategory.Plus.singleFunctor C 0).mapIso e) h

theorem rightDerivedAcyclic_of_isZero {X : C} (h : IsZero X) : RightDerivedAcyclic F X :=
  computesRightDerived_of_isZero F ((HomotopyCategory.Plus.singleFunctor C 0).map_isZero h)

theorem rightDerivedAcyclic_single (X : C) (n : ℤ) (h : RightDerivedAcyclic F X) :
    ComputesRightDerived F ((HomotopyCategory.Plus.singleFunctor C n).obj X) :=
  computesRightDerived_of_iso F
    (((HomotopyCategory.Plus.singleFunctors C).shiftIso (-n) n 0 (by omega)).app X)
    (computesRightDerived_shift F _ (-n) h)

/-- The canonical comparison of the two distinguished triangles
induced by the transformation of triangulated functors. -/
def derivedUnitTriangleMap (T : Triangle (HomotopyCategory.Plus C)) :
    (F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).mapTriangle.obj T ⟶
      (DerivedCategory.Plus.Qh ⋙ F.rightDerivedFunctorPlus).mapTriangle.obj T where
  hom₁ := F.rightDerivedFunctorPlusUnith.app T.obj₁
  hom₂ := F.rightDerivedFunctorPlusUnith.app T.obj₂
  hom₃ := F.rightDerivedFunctorPlusUnith.app T.obj₃
  comm₁ := F.rightDerivedFunctorPlusUnith.naturality T.mor₁
  comm₂ := F.rightDerivedFunctorPlusUnith.naturality T.mor₂
  comm₃ := by
    let τ := F.rightDerivedFunctorPlusUnith
    let A := F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh
    let B := DerivedCategory.Plus.Qh ⋙ F.rightDerivedFunctorPlus
    change (A.map T.mor₃ ≫ (A.commShiftIso (1 : ℤ)).hom.app T.obj₁) ≫
        (τ.app T.obj₁)⟦(1 : ℤ)⟧' =
      τ.app T.obj₃ ≫ B.map T.mor₃ ≫ (B.commShiftIso (1 : ℤ)).hom.app T.obj₁
    rw [Category.assoc, NatTrans.shift_app_comm τ (1 : ℤ) T.obj₁,
      ← Category.assoc, τ.naturality T.mor₃, Category.assoc]

/-- The objects computing the right derived functor are closed under
extensions in actual distinguished triangles. -/
theorem computesRightDerived_triangle_middle (T : Triangle (HomotopyCategory.Plus C))
    (hT : T ∈ distTriang _)
    (h₁ : ComputesRightDerived F T.obj₁) (h₃ : ComputesRightDerived F T.obj₃) :
    ComputesRightDerived F T.obj₂ :=
  isIso₂_of_isIso₁₃ (derivedUnitTriangleMap F T)
    ((F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).map_distinguished _ hT)
    ((DerivedCategory.Plus.Qh ⋙ F.rightDerivedFunctorPlus).map_distinguished _ hT)
    h₁ h₃

end TruthMines.Core.CategoryTheory
