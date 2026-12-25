/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

/-! # Comparison of limits on a common refinement

A change of diagrams over a refinement gives a map of the original limits
when the source comparison is invertible and the direct image preserves the
refined limit. No initiality of the indexing functor is required. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.Geometry.EtaleMotives.ChartDescent
variable {I J K C D : Type*} [Category* I] [Category* J] [Category* K]
  [Category* C] [Category* D]
  (F : I ⥤ C) (G : J ⥤ D) (a : K ⥤ I) (b : K ⥤ J) (P : D ⥤ C)
  [HasLimit F] [HasLimit G] [HasLimit (a ⋙ F)] [HasLimit (b ⋙ G)]
  [HasLimit ((b ⋙ G) ⋙ P)] [PreservesLimit (b ⋙ G) P] [IsIso (limit.pre G b)]
  (w : a ⋙ F ⟶ (b ⋙ G) ⋙ P)

def mapRefinedLimits : limit F ⟶ P.obj (limit G) :=
  limit.pre F a ≫ limMap w ≫ (preservesLimitIso P (b ⋙ G)).inv ≫ P.map (asIso (limit.pre G b)).inv

@[reassoc] theorem mapRefinedLimits_π (k : K) :
    mapRefinedLimits F G a b P w ≫ P.map (limit.π G (b.obj k)) =
      limit.π F (a.obj k) ≫ w.app k := by
  have h : (asIso (limit.pre G b)).inv ≫ limit.π G (b.obj k) = limit.π (b ⋙ G) k := by
    apply (Iso.inv_comp_eq _).mpr
    exact (limit.pre_π G b k).symm
  simp only [mapRefinedLimits, Category.assoc, ←Functor.map_comp, h, preservesLimitIso_inv_π,
    limMap_π, limit.pre_π_assoc]

end TruthMines.Core.Geometry.EtaleMotives.ChartDescent
