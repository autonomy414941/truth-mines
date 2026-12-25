/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-! # Pullback acts on scalar endomorphisms by the structure sheaf map -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
namespace TruthMines.Core.Geometry.EtaleMotives
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {X Y : Scheme.{u}}

def schemeScalarEnd (M : X.Modules) (a : Γ(X,⊤)) : M ⟶ M where
  val.app V := ModuleCat.ofHom (show Γ(M,V.unop) →ₗ[Γ(X,V.unop)] Γ(M,V.unop) from
    (X.presheaf.map (homOfLE (show V.unop ≤ ⊤ from le_top)).op a) • LinearMap.id)
  val.naturality := by
    rintro ⟨V⟩ ⟨W⟩ i
    ext m
    let rV := X.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op a
    let rW := X.presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op a
    have hr : X.presheaf.map i rV = rW := by
      change X.presheaf.map i (X.presheaf.map _ a) = _
      rw [← ConcreteCategory.comp_apply,← Functor.map_comp]
      rfl
    exact (congrArg (fun b : Γ(X,W) ↦ b • (M.presheaf.map i m : Γ(M,W))) hr.symm).trans
      (M.map_smul i.unop rV (m : Γ(M,V))).symm

theorem schemeScalarEnd_app (M : X.Modules) (a : Γ(X,⊤)) (U : X.Opens) (m : Γ(M,U)) :
    (schemeScalarEnd M a).app U m = (X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op a) • m := rfl

theorem schemeScalarEnd_push_map (f : X ⟶ Y) (M : X.Modules) (r : Γ(Y,⊤)) :
    (Scheme.Modules.pushforward f).map (schemeScalarEnd M (f.appTop r)) =
      schemeScalarEnd ((Scheme.Modules.pushforward f).obj M) r := by
  apply Scheme.Modules.hom_ext
  intro U
  ext m
  let n : Γ(M,f ⁻¹ᵁ U) := m
  change (X.presheaf.map (homOfLE (show f ⁻¹ᵁ U ≤ ⊤ from le_top)).op (f.appTop r)) • n =
    f.app U (Y.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op r) • n
  have he := f.naturality (homOfLE (show U ≤ ⊤ from le_top)).op
  exact congrArg (fun a : Γ(X,f ⁻¹ᵁ U) ↦ a • n) (congrArg (fun h : Γ(Y,⊤) ⟶ Γ(X,f ⁻¹ᵁ U) ↦ h r) he.symm)

theorem schemeScalarEnd_natural {M N : X.Modules} (f : M ⟶ N) (r : Γ(X,⊤)) :
    schemeScalarEnd M r ≫ f = f ≫ schemeScalarEnd N r := by
  apply Scheme.Modules.hom_ext
  intro V
  ext m
  exact f.app_smul _ _

theorem schemeScalarEnd_pullback (f : X ⟶ Y) (M : Y.Modules) (r : Γ(Y,⊤)) :
    (Scheme.Modules.pullback f).map (schemeScalarEnd M r) =
      schemeScalarEnd ((Scheme.Modules.pullback f).obj M) (f.appTop r) := by
  let A := Scheme.Modules.pullbackPushforwardAdjunction f
  apply (A.homEquiv _ _).injective
  rw [A.homEquiv_unit,A.homEquiv_unit,schemeScalarEnd_push_map]
  exact (A.unit.naturality (schemeScalarEnd M r)).symm.trans (schemeScalarEnd_natural (A.unit.app M) r)

end TruthMines.Core.Geometry.EtaleMotives
