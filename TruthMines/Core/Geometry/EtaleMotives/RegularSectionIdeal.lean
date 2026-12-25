/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.ZeroIdealGluing

/-! # Local equation ideals on open subschemes
Restriction of a globally generated ideal preserves its generators. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
namespace TruthMines.Core.Geometry.EtaleMotives
universe u
variable {X Y : Scheme.{u}}

set_option backward.isDefEq.respectTransparency false in
theorem ofIdealTop_comap_open (j : Y ⟶ X) [IsOpenImmersion j] (I : Ideal Γ(X,⊤)) :
    (Scheme.IdealSheafData.ofIdealTop I).comap j = Scheme.IdealSheafData.ofIdealTop (I.map j.appTop.hom) := by
  ext V : 2
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  simp only [Scheme.IdealSheafData.ofIdealTop_ideal]
  let e := (j.appIso V.val).commRingCatIsoToRingEquiv
  change Ideal.comap e.symm _ = _
  rw [Ideal.comap_symm e]
  change Ideal.map e.toRingHom _ = _
  rw [Ideal.map_map,Ideal.map_map]
  have he : e.toRingHom = (j.appIso V.val).hom.hom := rfl
  rw [he, ← CommRingCat.hom_comp, ← CommRingCat.hom_comp,j.appIso_hom', j.map_appLE]
  rfl

/-- Scheme-theoretic principal ideal of a section on an open chart. -/
def openSectionIdeal (U : X.Opens) (a : Γ(X,U)) : U.toScheme.IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop (Ideal.span {U.topIso.inv a})

set_option backward.isDefEq.respectTransparency false in
theorem openSectionIdeal_restrict {U W : X.Opens} (h : W ≤ U) (a : Γ(X,U)) :
    (openSectionIdeal U a).comap (X.homOfLE h) =
      openSectionIdeal W (X.presheaf.map (homOfLE h).op a) := by
  rw [openSectionIdeal,ofIdealTop_comap_open,Ideal.map_span,Set.image_singleton]
  change Scheme.IdealSheafData.ofIdealTop (Ideal.span {(X.homOfLE h).appTop (U.topIso.inv a)}) = _
  have eq : (X.homOfLE h).appTop (U.topIso.inv a) = W.topIso.inv (X.presheaf.map (homOfLE h).op a) := by
    have hh : U.topIso.inv ≫ (X.homOfLE h).appTop =
        X.presheaf.map (homOfLE h).op ≫ W.topIso.inv := by
      rw [Scheme.homOfLE_appTop, Scheme.Opens.topIso_inv,Scheme.Opens.topIso_inv,
        ← Functor.map_comp, ← Functor.map_comp]
      rfl
    exact congrArg (fun m : Γ(X,U) ⟶ Γ(W.toScheme,⊤) ↦ m a) hh
  rw [eq]
  rfl

end TruthMines.Core.Geometry.EtaleMotives
