module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings

/-! # Restricting coefficient rings commutes with sheafification
The comparison is an isomorphism because its underlying map of abelian
sheaves is exactly the identity on the associated sheaf, not because
sections of a sheafification coincide with its original presheaf.
-/

@[expose] public noncomputable section
open CategoryTheory
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
universe u
variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
  {R₀ S₀ : Cᵒᵖ ⥤ RingCat.{u}} {R S : Sheaf J RingCat.{u}}
  (α : R₀ ⟶ R.obj) (β : S₀ ⟶ S.obj)
  [Presheaf.IsLocallyInjective J α] [Presheaf.IsLocallySurjective J α]
  [Presheaf.IsLocallyInjective J β] [Presheaf.IsLocallySurjective J β]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}] [HasWeakSheafify J AddCommGrpCat.{u}]
  (q : R₀ ⟶ S₀) (ψ : R ⟶ S) (h : α ≫ ψ.hom = q ≫ β)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The additive sheafification unit, with its actual scalar compatibility
under a commuting square of coefficient rings. -/
def restrictSheafificationUnit (M : PresheafOfModules.{u} S₀) :
    (PresheafOfModules.restrictScalars q).obj M ⟶
      (PresheafOfModules.restrictScalars α).obj ((SheafOfModules.forget R).obj
        ((SheafOfModules.restrictScalars ψ).obj ((PresheafOfModules.sheafification β).obj M))) := by
  let N := (PresheafOfModules.sheafification β).obj M
  let v := (PresheafOfModules.sheafificationAdjunction β).unit.app M
  refine PresheafOfModules.homMk ((PresheafOfModules.toPresheaf S₀).map v) ?_
  intro U r x
  let r' : R₀.obj U := r
  let x' : M.obj U := x
  have hr := DFunLike.congr_fun (congrArg RingCat.Hom.hom (NatTrans.congr_app h U)) r'
  have hv := (v.app U).hom.map_smul ((q.app U) r') x'
  exact hv.trans (congrArg (fun z : S.obj.obj U => z • (show N.val.obj U from v.app U x')) hr.symm)

/-- Natural coefficient-restriction comparison on each module. -/
def sheafifyRestrictedIso (M : PresheafOfModules.{u} S₀) :
    (PresheafOfModules.sheafification α).obj ((PresheafOfModules.restrictScalars q).obj M) ≅
      (SheafOfModules.restrictScalars ψ).obj ((PresheafOfModules.sheafification β).obj M) := by
  let N := (SheafOfModules.restrictScalars ψ).obj ((PresheafOfModules.sheafification β).obj M)
  let v := restrictSheafificationUnit α β q ψ h M
  let w := (PresheafOfModules.sheafificationHomEquiv α (F := N)).symm v
  let U := SheafOfModules.toSheaf.{u} R
  let a := sheafificationAdjunction J AddCommGrpCat.{u}
  let i : U.obj ((PresheafOfModules.sheafification α).obj ((PresheafOfModules.restrictScalars q).obj M)) ≅ U.obj N := Iso.refl _
  have hw : U.map w = i.hom := by
    rw [show U.map w = _ from PresheafOfModules.toSheaf_map_sheafificationHomEquiv_symm α v]
    apply (a.homEquiv M.presheaf (U.obj N)).injective
    let e := a.homEquiv M.presheaf (U.obj N)
    change e (e.symm ((PresheafOfModules.toPresheaf R₀).map v)) = e (𝟙 (U.obj N))
    rw [Equiv.apply_symm_apply]
    exact (a.homEquiv_id M.presheaf).symm
  have : IsIso (U.map w) := by rw [hw]; exact i.isIso_hom
  have : IsIso w := isIso_of_reflects_iso w U
  exact asIso w

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
