/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.LineMapQuotientSection
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.LineBundleZeroBaseChange

/-! # Local equations of the section represented by a line morphism

On every simultaneous trivialization the value of the quotient-line
section differs from the actual map coefficient only by a unit. This
removes all dependence on an identification A⊗A⁻¹≅O in zero schemes. -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TensorProduct
open TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ZariskiHKR.DenseModuleSite
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.SchemeLineInverse
universe u
variable {X : Scheme.{u}} {A B : X.Modules} (D : SchemeLineInverse A) (b : A ⟶ B)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem mapSection_restrict (U : X.Opens) :
    (D.quotient B).presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op (D.mapSection b) =
      (sheafTensorMap X.sheaf b (𝟙 D.dual)).val.app (op U) (D.pairing.inv.val.app (op U) (1 : Γ(X,U))) := by
  let z := D.pairing.inv ≫ sheafTensorMap X.sheaf b (𝟙 D.dual)
  have H := PresheafOfModules.naturality_apply z.val (homOfLE (show U ≤ ⊤ from le_top)).op (1 : Γ(X,⊤))
  change z.val.app (op U) (X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op (1 : Γ(X,⊤))) = _ at H
  rw [map_one] at H
  exact H.symm

set_option maxHeartbeats 550000 in
private theorem tensor_pure {A' B' L : X.Modules} (φ : A' ⟶ B') (V : X.Opens)
    (m : Γ(A',V)) (n : Γ(L,V)) :
    let unit (P Q : X.Modules) := ((TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ZariskiHKR.DenseModuleSite.moduleSheafifyAdj X.sheaf).unit.app (sectionTensor X.sheaf P Q)).app (op V)
    (sheafTensorMap X.sheaf φ (𝟙 L)).val.app (op V) (unit A' L (m ⊗ₜ[Γ(X,V)] n)) =
      unit B' L ((φ.app V m) ⊗ₜ[Γ(X,V)] n) := by
  let γ := sectionTensorMap X.sheaf φ (𝟙 L)
  let η := (TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ZariskiHKR.DenseModuleSite.moduleSheafifyAdj X.sheaf).unit
  have H := congrArg (fun h ↦ (PresheafOfModules.Hom.app h (op V)) (m ⊗ₜ[Γ(X,V)] n)) (η.naturality γ)
  have he : γ.app (op V) (m ⊗ₜ[Γ(X,V)] n) = (φ.app V m) ⊗ₜ[Γ(X,V)] n :=
    ModuleCat.MonoidalCategory.tensorHom_tmul (R := Γ(X,V)) (φ.val.app (op V)) (𝟙 (L.val.obj (op V))) m n
  dsimp only
  change _ = (η.app (sectionTensor X.sheaf B' L)).app (op V) _
  rw [← he]
  exact H.symm

theorem tensorMap_frame {U : X.Opens} (a : OpenModuleFrame A U) (c : OpenModuleFrame B U)
    (d : OpenModuleFrame D.dual U) (r : Γ(X,U)) :
    let z := (openFrameEquiv c le_rfl).symm (b.app U (openFrameEquiv a le_rfl r))
    (sheafTensorMap X.sheaf b (𝟙 D.dual)).val.app (op U)
      (openFrameEquiv (tensorOpenFrame A D.dual a d) le_rfl r) =
      openFrameEquiv (tensorOpenFrame B D.dual c d) le_rfl z := by
  dsimp only
  rw [tensorOpenFrame_eval,tensorOpenFrame_eval,tensorFrameEquiv_apply,tensorFrameEquiv_apply,tensor_pure]
  rw [LinearEquiv.apply_symm_apply]

/-- The scalar coefficient under any product frame agrees with the line
map coefficient up to the invertible scalar comparing tensor trivializations. -/
theorem mapSection_coordinate {U : X.Opens} (hU : Nonempty U)
    (a : OpenModuleFrame A U) (c : OpenModuleFrame B U) (d : OpenModuleFrame D.dual U) :
    ∃ t : Γ(X,U)ˣ,
      sectionFrameCoordinate (⟨U,hU,tensorOpenFrame B D.dual c d⟩ : RationalFrame (D.quotient B))
        (D.mapSection b) U le_rfl =
        t.val * (openFrameEquiv c le_rfl).symm (b.app U (openFrameEquiv a le_rfl 1)) := by
  let T := openFrameEquiv (tensorOpenFrame A D.dual a d) (le_refl U)
  let J := openFrameEquiv (restrictGlobalModuleFrame D.pairing.symm U) (le_refl U)
  let t := basisTransitionUnit T J
  refine ⟨t,?_⟩
  have ht : T t.val = D.pairing.inv.val.app (op U) (1 : Γ(X,U)) := basisTransitionUnit_spec T J
  unfold sectionFrameCoordinate
  rw [mapSection_restrict,← ht]
  change (openFrameEquiv (tensorOpenFrame B D.dual c d) (le_refl U)).symm ((sheafTensorMap X.sheaf b (𝟙 D.dual)).val.app (op U)
    (openFrameEquiv (tensorOpenFrame A D.dual a d) le_rfl t.val)) = _
  rw [tensorMap_frame,LinearEquiv.symm_apply_apply]
  conv_lhs => rw [show t.val = t.val • (1 : Γ(X,U)) by simp]
  rw [map_smul]
  change (openFrameEquiv c le_rfl).symm ((b.val.app (op U)).hom (t.val • openFrameEquiv a le_rfl 1)) = _
  rw [map_smul,map_smul,smul_eq_mul]
  rfl

/-- The scheme-theoretic zero ideal of a line morphism has precisely
its usual local coefficient as equation, independently of all duality choices. -/
theorem mapSection_zero_on_frame [_root_.AlgebraicGeometry.IsNoetherian X]
    (hB : IsRankOneSchemeModule B) {U : X.Opens} (hU : Nonempty U)
    (a : OpenModuleFrame A U) (c : OpenModuleFrame B U) (d : OpenModuleFrame D.dual U) :
    (sectionZeroIdeal (isRankOneSchemeModule_tensor hB D.line) (D.mapSection b)).comap U.ι =
      openSectionIdeal U ((openFrameEquiv c le_rfl).symm (b.app U (openFrameEquiv a le_rfl 1))) := by
  obtain ⟨t,ht⟩ := D.mapSection_coordinate b hU a c d
  rw [sectionZeroIdeal_restrict_frame _ _ (⟨U,hU,tensorOpenFrame B D.dual c d⟩ : RationalFrame (D.quotient B)) le_rfl,ht]
  unfold openSectionIdeal
  rw [map_mul,Ideal.span_singleton_mul_left_unit (t.isUnit.map U.topIso.inv.hom)]
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.SchemeLineInverse
