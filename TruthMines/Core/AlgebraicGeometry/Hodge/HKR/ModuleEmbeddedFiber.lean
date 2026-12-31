module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.ModuleFlatPullback

/-! # Stalks of modules pushed forward from an embedded subspace

The identification is the canonical map induced by restriction to
inverse images of neighbourhoods, including its stalk scalar action.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open TopCat.Presheaf

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y : TopCat.{u}} (f : X ⟶ Y)
  {R : Y.Sheaf CommRingCat.{u}} {S : X.Sheaf CommRingCat.{u}}
  (φ : R ⟶ (TopCat.Sheaf.pushforward CommRingCat f).obj S) (x : X)

/-- Direct image along the given (not necessarily local) morphism of ringed spaces. -/
abbrev coefficientPushforward : ringModules S ⥤ ringModules R :=
  SheafOfModules.pushforward.{u} (F := Opens.map f) (underlyingScalarMap f φ)

/-- The canonical restriction of germs from the target of a continuous map
to the source, with the correct restriction of the stalk scalar action. -/
def modulePushFiberMap (M : ringModules S) :
    (moduleFiberFunctor R (f x)).obj ((coefficientPushforward f φ).obj M) ⟶
      (ModuleCat.restrictScalars (coefficientStalkMap f φ x).hom).obj ((moduleFiberFunctor S x).obj M) :=
  (sheafFiberPointEquiv R (f x) _ _).symm
    ((coefficientPushforward f φ).map ((sheafFiberPointEquiv S x M _) (𝟙 _)) ≫
      (modulePointPushIso f φ x).hom.app _)

theorem modulePushFiberMap_germ (M : ringModules S) (U : Opens Y) (h : f x ∈ U)
    (z : M.val.obj (op ((Opens.map f).obj U))) :
    modulePushFiberMap f φ x M
      (germ (X := Y) (C := Ab) ((coefficientPushforward f φ).obj M).val.presheaf U (f x) h z) =
      germ (X := X) (C := Ab) M.val.presheaf ((Opens.map f).obj U) x h z :=
  toFiberLinear_germ R.obj (f x) ((coefficientPushforward f φ).obj M).val _
    (((coefficientPushforward f φ).map ((sheafFiberPointEquiv S x M _) (𝟙 _)) ≫
      (modulePointPushIso f φ x).hom.app _).val) U h z

/-- On underlying abelian groups this is precisely the native
continuous-map comparison of stalks. -/
theorem modulePushFiberMap_underlying (M : ringModules S) :
    (forget₂ _ Ab.{u}).map (modulePushFiberMap f φ x M) =
      stalkPushforward Ab.{u} f M.val.presheaf x := by
  apply stalk_hom_ext
  intro U h
  ext z
  exact (modulePushFiberMap_germ f φ x M U h z).trans
    (ConcreteCategory.congr_hom (stalkPushforward_germ Ab.{u} f M.val.presheaf U x h) z).symm

/-- In particular, if the subspace has the induced topology,
the underlying map is an isomorphism of modules over the target stalk. -/
theorem modulePushFiberMap_isIso (hf : Topology.IsInducing f) (M : ringModules S) :
    IsIso (modulePushFiberMap f φ x M) := by
  let U := forget₂ (ModuleCat.{u} (stalk (X := Y) (C := CommRingCat) R.obj (f x))) Ab.{u}
  have : IsIso (U.map (modulePushFiberMap f φ x M)) := by
    rw [show U.map (modulePushFiberMap f φ x M) = _ from modulePushFiberMap_underlying f φ x M]
    exact stalkPushforward.stalkPushforward_iso_of_isInducing Ab.{u} hf M.val.presheaf x
  exact isIso_of_reflects_iso _ U

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR
