/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ZeroIdealGluing

/-! # Local equation ideals on open subschemes
Restriction of a globally generated ideal preserves its generators. -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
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

set_option backward.isDefEq.respectTransparency false in
/-- Compute the actual ambient ideal on every affine chart contained in a
trivializing open. No equality of set-theoretic supports is substituted. -/
theorem ideal_of_principal_restriction (I : X.IdealSheafData) (U : X.Opens) (a : Γ(X,U))
    (h : I.comap U.ι = openSectionIdeal U a) (V : U.toScheme.affineOpens) :
    I.ideal ⟨U.ι ''ᵁ V.val,V.prop.image_of_isOpenImmersion _⟩ =
      Ideal.span {X.presheaf.map (homOfLE (U.ι_image_le V.val)).op a} := by
  have hh := congrArg (fun J : U.toScheme.IdealSheafData ↦ J.ideal V) h
  simp only [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,Scheme.Opens.ι_appIso,
    Iso.refl_inv,openSectionIdeal,
    Scheme.IdealSheafData.ofIdealTop_ideal,Ideal.map_span,Set.image_singleton] at hh
  have he : U.topIso.inv ≫ U.toScheme.presheaf.map (homOfLE (show V.val ≤ ⊤ from le_top)).op =
      X.presheaf.map (homOfLE (U.ι_image_le V.val)).op := by
    rw [Scheme.Opens.topIso_inv,Scheme.Opens.toScheme_presheaf_map,← Functor.map_comp]
    rfl
  have he' := congrArg (fun m : Γ(X,U) ⟶ Γ(X,U.ι ''ᵁ V.val) ↦ m a) he
  change U.toScheme.presheaf.map (homOfLE (show V.val ≤ ⊤ from le_top)).op (U.topIso.inv a) = _ at he'
  rw [← he']
  have hid (J : Ideal Γ(X,U.ι ''ᵁ V.val)) : J.comap (CommRingCat.Hom.hom (𝟙 Γ(X,U.ι ''ᵁ V.val))) = J := by
    ext b
    rfl
  rw [hid] at hh
  exact hh

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
