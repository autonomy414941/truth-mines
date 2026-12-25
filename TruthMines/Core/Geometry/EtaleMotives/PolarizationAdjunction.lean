/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.ProjectiveTwistIsomorphism
public import TruthMines.Core.Geometry.EtaleMotives.OpenSectionAdjunction
public import Mathlib.CategoryTheory.Adjunction.Unique

/-! # Transporting local polarization isomorphisms through adjunctions

We compare actual sheaf morphisms. The expected change of the two
pushforward descriptions is part of the equality, not just an abstract
isomorphism between the source and target modules.
-/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace TruthMines.Core.Geometry.EtaleMotives.ChartDescent
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem doubleAdjoint {C D T : Type*} [Category* C] [Category* D] [Category* T]
    {L : C ⥤ D} {R : D ⥤ C} {L' : D ⥤ T} {R' : T ⥤ D} (a : L ⊣ R) (b : L' ⊣ R')
    {M : C} {N : D} {S : T} (t : M ⟶ R.obj N) (v : N ⟶ R'.obj S) :
    ((a.comp b).homEquiv _ _).symm (t ≫ R.map v) =
      L'.map ((a.homEquiv _ _).symm t) ≫ (b.homEquiv _ _).symm v := by
  apply ((a.comp b).homEquiv _ _).injective
  rw [Equiv.apply_symm_apply,Adjunction.comp_homEquiv]
  change t ≫ R.map v = a.homEquiv _ _ (b.homEquiv _ _ (L'.map ((a.homEquiv _ _).symm t) ≫ (b.homEquiv _ _).symm v))
  rw [b.homEquiv_naturality_left,Equiv.apply_symm_apply,a.homEquiv_naturality_right,Equiv.apply_symm_apply]

theorem transportedAdjointIso {C D : Type*} [Category* C] [Category* D]
    {L L' : C ⥤ D} {R R' : D ⥤ C} (a : L ⊣ R) (b : L' ⊣ R') (e : R ≅ R')
    {M : C} {N : D} (t : M ⟶ R.obj N) [IsIso ((a.homEquiv _ _).symm t)] :
    IsIso ((b.homEquiv _ _).symm (t ≫ e.hom.app N)) := by
  let c := a.ofNatIsoRight e
  let z := (a.homEquiv _ _).symm t
  let w := (b.leftAdjointUniq c).hom.app M
  have hw : b.homEquiv _ _ (w ≫ z) = t ≫ e.hom.app N := by
    rw [b.homEquiv_naturality_right,show b.homEquiv _ _ w = c.unit.app M from
      Adjunction.homEquiv_leftAdjointUniq_hom_app b c M,←c.homEquiv_unit]
    rw [Adjunction.homEquiv_ofNatIsoRight_apply,Equiv.apply_symm_apply]
  rw [←hw,Equiv.symm_apply_apply]
  exact IsIso.comp_isIso (f := w) (h := z)

theorem iso_of_chartPullbacks {X : Scheme.{u}} {M N : X.Modules} (g : M ⟶ N)
    {I : Type u} {Z : I → Scheme.{u}} (j : ∀ i, Z i ⟶ X) [∀ i, IsOpenImmersion (j i)]
    (hc : ⨆ i, (j i).opensRange = ⊤) (H : ∀ i, IsIso ((Scheme.Modules.pullback (j i)).map g)) : IsIso g := by
  apply iso_on_module_cover g _ hc
  intro i W hW
  let a := Scheme.Modules.pullbackPushforwardAdjunction (j i)
  have : IsIso ((a.unit.app M).app W) := isIso_pullbackUnit_app (j i) M W hW
  have : IsIso ((a.unit.app N).app W) := isIso_pullbackUnit_app (j i) N W hW
  have : IsIso (((Scheme.Modules.pullback (j i)).map g).app ((j i) ⁻¹ᵁ W)) :=
    Scheme.Modules.Hom.isIso_iff_isIso_app.mp (H i) _
  have he : g.app W ≫ (a.unit.app N).app W = (a.unit.app M).app W ≫
      ((Scheme.Modules.pullback (j i)).map g).app ((j i) ⁻¹ᵁ W) :=
    congrArg (fun q ↦ Scheme.Modules.Hom.app q W) (a.unit.naturality g)
  have : IsIso (g.app W ≫ (a.unit.app N).app W) := he ▸ inferInstance
  exact (ConcreteCategory.isIso_iff_bijective _).mp (IsIso.of_isIso_comp_right (g.app W) ((a.unit.app N).app W))

end TruthMines.Core.Geometry.EtaleMotives.ChartDescent
