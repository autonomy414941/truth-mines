/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-! # Recognizing an open-chart isomorphism on sections

An open-immersion adjoint is invertible precisely when the original map
on sections is invertible on the opens lying in its image. -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory Opposite
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChartDescent
universe u
variable {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j]
open Scheme.Modules
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Restriction to an open immersion is unchanged on opens contained in its image. -/
theorem isIso_restrictUnit_app (M : Y.Modules) (U : Y.Opens) (h : U ≤ j.opensRange) :
    IsIso (((restrictAdjunction j).unit.app M).app U) := by
  rw [restrictAdjunction_unit_app_app]
  have e : j ''ᵁ (j ⁻¹ᵁ U) = U := by rw [Scheme.Hom.image_preimage_eq_opensRange_inf,inf_eq_right.mpr h]
  have hh : homOfLE (j.image_preimage_le U) = eqToHom e := Subsingleton.elim _ _
  rw [hh,eqToHom_op,eqToHom_map]; exact (eqToIso (congrArg (fun W : Y.Opens ↦ Γ(M,W)) e.symm)).isIso_hom

theorem isIso_pullbackUnit_app (M : Y.Modules) (U : Y.Opens) (h : U ≤ j.opensRange) :
    IsIso (((pullbackPushforwardAdjunction j).unit.app M).app U) := by
  have he := Adjunction.unit_leftAdjointUniq_hom_app (restrictAdjunction j) (pullbackPushforwardAdjunction j) M
  rw [← he,Hom.comp_app]
  have := isIso_restrictUnit_app j M U h
  infer_instance

variable {M : Y.Modules} {N : X.Modules}
theorem isIso_chartAdjoint_iff (f : M ⟶ (pushforward j).obj N) :
    IsIso (((pullbackPushforwardAdjunction j).homEquiv _ _).symm f) ↔
      ∀ U : Y.Opens, U ≤ j.opensRange → IsIso (f.app U) := by
  let a := pullbackPushforwardAdjunction j
  let b := (a.homEquiv _ _).symm f
  have H : a.unit.app M ≫ (pushforward j).map b = f :=
    (a.homEquiv_unit _ _ b).symm.trans ((a.homEquiv _ _).apply_symm_apply f)
  have H' (U : Y.Opens) : (a.unit.app M).app U ≫ b.app (j ⁻¹ᵁ U) = f.app U := by
    exact congrArg (fun p : M ⟶ (pushforward j).obj N ↦ p.app U) H
  constructor
  · intro hb U hU
    have : IsIso b := hb
    have : IsIso ((a.unit.app M).app U) := isIso_pullbackUnit_app j M U hU
    have : IsIso (b.app (j ⁻¹ᵁ U)) := Hom.isIso_iff_isIso_app.mp ‹IsIso b› _
    rw [← H']; exact IsIso.comp_isIso (f := (a.unit.app M).app U) (h := b.app (j ⁻¹ᵁ U))
  · intro h
    change IsIso b
    apply Hom.isIso_iff_isIso_app.mpr
    intro V
    let U := j ''ᵁ V
    have hU : U ≤ j.opensRange := fun _ hx ↦ ⟨_,hx.choose_spec.2⟩
    have : IsIso ((a.unit.app M).app U) := isIso_pullbackUnit_app j M U hU
    have : IsIso ((a.unit.app M).app U ≫ b.app (j ⁻¹ᵁ U)) := (H' U) ▸ h U hU
    have Hiso := IsIso.of_isIso_comp_left ((a.unit.app M).app U) (b.app (j ⁻¹ᵁ U))
    exact (congrArg (fun W : X.Opens ↦ IsIso (b.app W)) (j.preimage_image_eq V)).mp Hiso

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChartDescent
