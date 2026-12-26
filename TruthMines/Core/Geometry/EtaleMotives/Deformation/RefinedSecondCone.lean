/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.RefinedFirstCone
/-! # Pull to the second bundle without imposing Tor-independence on either test -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
open ChangeAmbient ChowPush
@[expose] public noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k] {T Y X : Scheme.{u}} (e : T ⟶ Y) [IsProper e]
  (f : Y ⟶ X) (I : X.IdealSheafData) (r : ℕ) (hr : LocallyRegularSequence I r)
  (s : Y ⟶ Spec (.of k)) [AlgebraicGeometry.IsNoetherian Y] [AlgebraicGeometry.IsNoetherian T]
  [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
attribute [local instance] NormalDeformation.centerNoetherian NormalDeformation.bundleNoetherian
local notation "i" => (I.comap f).subschemeι
local notation "i'" => (I.comap (e ≫ f)).subschemeι
local notation "j" => testCenterMap e f I
local notation "π" => pulledNormalProjection f I r hr
local notation "π'" => pulledNormalProjection (e ≫ f) I r hr
local notation "b" => testBundleMap e f I r hr
local notation "u" => refinedConeEmbedding (e ≫ f) I r hr
local notation "sq" => testBundle_cartesian e f I r hr
local notation "hq" => VectorTotalSpace.pureFibers _ r (pulledFrames (e ≫ f) I r hr)
local notation "hp" => VectorTotalSpace.pureFibers _ r (pulledFrames f I r hr)
omit [IsProper e] in
theorem testBundle_fieldCompatible (t : T ⟶ Spec (.of k)) (w : e ≫ s = t) :
    (b) ≫ (π) ≫ (i) ≫ s = (π') ≫ (i') ≫ t := by
  subst t
  exact testBundle_field e f I s r hr
theorem pull_proper_refined_cone (t : T ⟶ Spec (.of k))
    [LocallyOfFiniteType t] [QuasiCompact t] [IsSeparated t]
    (w : e ≫ s = t) (wj : (j) ≫ (i) ≫ s = (i') ≫ t)
    (p : ℤ) (y : ChowGroup (.ofField t) (p+r)) :
    chowFlatPull (π) ((i) ≫ s) hp p
      (properChowPushOver (j) ((i) ≫ s) ((i') ≫ t) wj p
        (refinedGysin (e ≫ f) I r hr t p y)) =
    properChowPushOver (b) ((π) ≫ (i) ≫ s) ((π') ≫ (i') ≫ t)
      (testBundle_fieldCompatible e f I r hr s t w) (p+r)
        (coneClassInNormalBundle (e ≫ f) I r hr t (p+r) y) := by
  have c := DFunLike.congr_fun
    (properFlatOver (b) (π') (π) (j) sq ((i) ≫ s) ((i') ≫ t) wj
      (testBundle_fieldCompatible e f I r hr s t w) hq hp p)
    (refinedGysin (e ≫ f) I r hr t p y)
  simp only [AddMonoidHom.comp_apply,flatPull_refinedGysin] at c
  exact c.symm
end
end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
