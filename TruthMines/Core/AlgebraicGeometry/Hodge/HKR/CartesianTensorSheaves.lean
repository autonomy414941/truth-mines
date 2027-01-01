module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.CartesianTensorDuality
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.TensorProjectiveDescent
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.DenseModuleTensor
public import Mathlib.CategoryTheory.Adjunction.Restrict
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Tensor duality on all module sheaves on a module site

Both tensor functors preserve the sheaf category. Their two adjunctions
are obtained by restricting the chart adjunction in either direction. In
particular these functors are exact without requiring their arguments to
be quasi-coherent or cartesian.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Opposite
open scoped TensorProduct ChangeOfRings

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ZariskiHKR

universe u
variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
variable {R : Cᵒᵖ ⥤ CommRingCat.{u}}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Scalar-extension comparisons are invariant under isomorphism of module
diagrams. Both directions of the square use the actual restriction maps. -/
theorem cartesianComparison_of_iso {P Q : PresheafOfModulesOfCommRing.{u} R}
    (s : P ≅ Q) {U V : Cᵒᵖ} (e : U ⟶ V) [IsIso (comparison P e)] :
    IsIso (comparison Q e) := by
  let a := (PresheafOfModules.evaluation _ U).mapIso s
  let b := (PresheafOfModules.evaluation _ V).mapIso s
  let v := (extensionFunctor e).mapIso a
  have k : v.hom ≫ comparison Q e = comparison P e ≫ b.hom := by
    apply ModuleCat.ExtendScalars.hom_ext
    intro x
    change comparison Q e ((1 : R.obj V) ⊗ₜ[R.obj U,(R.map e).hom] (s.hom.app U x)) =
      s.hom.app V (comparison P e ((1 : R.obj V) ⊗ₜ[R.obj U,(R.map e).hom] x))
    rw [comparison_one, comparison_one]
    exact (PresheafOfModules.naturality_apply s.hom e x).symm
  have eq : comparison Q e = (v.symm ≪≫ asIso (comparison P e) ≪≫ b).hom := by
    rw [← cancel_epi v.hom, k]
    simp
  rw [eq]
  infer_instance

/-- Double duality for a finite projective module diagram, with its true
restrictions on both duals. -/
@[no_expose] def cartesianBidualIso (P : PresheafOfModulesOfCommRing.{u} R)
    (h : ∀ ⦃U V⦄ (e : U ⟶ V), IsIso (comparison P e))
    (hd : ∀ ⦃U V⦄ (e : U ⟶ V), IsIso (comparison (dualPresheaf P h) e))
    [∀ U, Module.Finite (R.obj U) (P.obj U)] [∀ U, Module.Projective (R.obj U) (P.obj U)] :
    P ≅ dualPresheaf (dualPresheaf P h) hd :=
  PresheafOfModulesOfCommRing.isoMk (fun U => (Module.evalEquiv (R.obj U) (P.obj U)).toModuleIso)
    (by
      intro U V e
      let : IsIso (comparison P e) := h e
      let : IsIso (comparison (dualPresheaf P h) e) := hd e
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply dual_eq_of_image (dualPresheaf P h) e
      intro y
      change Module.Dual (R.obj U) (P.obj U) at y
      change dualMove P e y (P.map e x) = dualMove (dualPresheaf P h) e
        ((Module.evalEquiv (R.obj U) (P.obj U)) x) ((dualPresheaf P h).map e y)
      rw [dualMove_on_image, dualMove_on_image]
      rfl)

variable (S : Sheaf J CommRingCat.{u})

/-- Sheaf stability for tensoring by a fixed chart diagram. Only used to lift
the tensor functor; projective chart descent supplies it for both factors. -/
abbrev TensorPreservesSheaves (P : PresheafOfModulesOfCommRing.{u} S.obj) :=
  ∀ M : SheafOfModules.{u} (DenseModuleSite.underlyingRing S),
    Presheaf.IsSheaf J ((tensorLeft P).obj M.val).presheaf

/-- Tensor on the affine site with its actual (already sheafy) chart values. -/
def chartSheafTensor (P : PresheafOfModulesOfCommRing.{u} S.obj) (hs : TensorPreservesSheaves S P) :
    SheafOfModules.{u} (DenseModuleSite.underlyingRing S) ⥤
      SheafOfModules.{u} (DenseModuleSite.underlyingRing S) where
  obj M := ⟨(tensorLeft P).obj M.val, hs M⟩
  map f := ⟨(tensorLeft P).map f.val⟩
  map_id _ := SheafOfModules.hom_ext ((tensorLeft P).map_id _)
  map_comp _ _ := SheafOfModules.hom_ext ((tensorLeft P).map_comp _ _)

/-- Restriction of the presheaf adjunction to the full subcategory of sheaves. -/
def chartSheafTensorAdjunction (P Q : PresheafOfModulesOfCommRing.{u} S.obj)
    (hP : TensorPreservesSheaves S P) (hQ : TensorPreservesSheaves S Q)
    (adj : tensorLeft P ⊣ tensorLeft Q) :
    chartSheafTensor S P hP ⊣ chartSheafTensor S Q hQ :=
  adj.restrictFullyFaithful (SheafOfModules.fullyFaithfulForget _) (SheafOfModules.fullyFaithfulForget _)
    (Iso.refl _) (Iso.refl _)

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ZariskiHKR
