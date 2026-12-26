/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.OrderedRefinedIntersection
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.ProperRefinedGysin
/-! # Pull an ordered pair of refined intersections up to the first normal bundle -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
open ChangeAmbient ChowPush
@[expose] public noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k] {S X Y : Scheme.{u}}
attribute [local instance] NormalDeformation.centerNoetherian NormalDeformation.bundleNoetherian
attribute [local instance] testCenter_flat testCenter_lft testCenter_qc
variable (f : S ⟶ X) (I : X.IdealSheafData) (r : ℕ) (hr : LocallyRegularSequence I r)
variable (s : S ⟶ Spec (.of k)) [AlgebraicGeometry.IsNoetherian S]
  [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
local notation "iA" => (I.comap f).subschemeι
local notation "pA" => pulledNormalProjection f I r hr
theorem flatPull_gysinOnAt (p n : ℤ) (e : n=p+r) (x : ChowGroup (.ofField s) n) :
    fieldFlatChowPull pA (iA ≫ s) _ rfl
      (VectorTotalSpace.pureFibers _ r (pulledFrames f I r hr)) p n e
      (gysinOnAt f I _ rfl r hr s p n e x) = coneClassInNormalBundle f I r hr s n x := by
  subst n
  exact flatPull_refinedGysin f I r hr s p x

variable (g : S ⟶ Y) (J : Y.IdealSheafData) (d : ℕ) (hd : LocallyRegularSequence J d)
local notation "iB" => (J.comap g).subschemeι
local notation "pB" => pulledNormalProjection g J d hd
local notation "hB" => VectorTotalSpace.pureFibers _ d (pulledFrames g J d hd)
local notation "fB" => iB ≫ f
local notation "sB" => iB ≫ s
local notation "w" => testCenterMap pB fB I
local notation "sW" => (I.comap fB).subschemeι ≫ sB
local notation "sW'" => (I.comap (pB ≫ fB)).subschemeι ≫ pB ≫ sB
/-- Flat change of the second operation along the first normal-bundle
projection turns the first Gysin value precisely into the supported cone
class (not a putative flat pull of an inverse-image conormal bundle). -/
theorem orderedGysin_firstBundle (p : ℤ) (x : ChowGroup (.ofField s) ((p+d)+r)) :
    fieldFlatChowPull w sW sW' (testCenter_field pB fB I sB) (testCenter_pure pB fB I hB) p (p+d) rfl
      (refinedGysin fB I r hr sB p
        (gysinOnAt g J _ rfl d hd s (p+r) ((p+d)+r) (by omega) x)) =
    refinedGysin (pB ≫ fB) I r hr (pB ≫ sB) (p+d)
      (coneClassInNormalBundle g J d hd s ((p+d)+r) x) := by
  rw [refinedGysin_flat pB fB I r hr sB hB,
      flatPull_gysinOnAt g J d hd s (p+r) ((p+d)+r) (by omega)]
end
end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
