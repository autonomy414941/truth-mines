/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.RefinedOrderedProper
/-! # The cone of the first centre computes the ordered refined intersection -/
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
  testCenter_flat testCenter_lft testCenter_qc
variable (f : S ⟶ X) (I : X.IdealSheafData) (r : ℕ) (hr : LocallyRegularSequence I r)
variable (s : S ⟶ Spec (.of k)) [AlgebraicGeometry.IsNoetherian S]
  [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
variable (g : S ⟶ Y) (J : Y.IdealSheafData) (d : ℕ) (hd : LocallyRegularSequence J d)
local notation "b" => J.comap g
local notation "iB" => (b).subschemeι
local notation "pB" => pulledNormalProjection g J d hd
local notation "eB" => refinedConeEmbedding g J d hd
local notation "qB" => globalConeInclusion (b) ≫ globalToOriginal (b)
local notation "hB" => VectorTotalSpace.pureFibers _ d (pulledFrames g J d hd)
local notation "fB" => iB ≫ f
local notation "sB" => iB ≫ s
local notation "sN" => pB ≫ sB
local notation "sC" => globalConeInclusion (b) ≫ globalToOriginal (b) ≫ s
local notation "fN" => pB ≫ fB
local notation "w" => testCenterMap pB fB I
local notation "sW" => (I.comap fB).subschemeι ≫ sB
local notation "sW'" => (I.comap fN).subschemeι ≫ sN
local notation "j'" => testCenterMap eB fN I
local notation "sS'" => (I.comap (eB ≫ fN)).subschemeι ≫ sC
theorem firstCone_compatibleField : j' ≫ sW' = sS' := by
  exact (testCenter_field eB fN I sN).trans (congrArg
    ((I.comap (eB ≫ fN)).subschemeι ≫ ·) (refinedConeEmbedding_over_field g J d hd s))
/-- A genuine one-sided evaluation. After one (flat) bundle pull the first
Gysin specialization lies on the first intrinsic cone, from which its further
Gysin operation is pushed forward. No base change of that cone is asserted. -/
theorem orderedGysin_firstCone (p : ℤ) (x : ChowGroup (.ofField s) ((p+d)+r)) :
    fieldFlatChowPull w sW sW' (testCenter_field pB fB I sB) (testCenter_pure pB fB I hB) p (p+d) rfl
      (refinedGysin fB I r hr sB p
        (gysinOnAt g J _ rfl d hd s (p+r) ((p+d)+r) (by omega) x)) =
    properChowPushOver j' sW' sS' (firstCone_compatibleField f I s g J d hd) (p+d)
      (refinedGysin (eB ≫ fN) I r hr sC (p+d) (specializationToNormalCone s b ((p+d)+r) x)) := by
  rw [orderedGysin_firstBundle]
  exact (proper_refinedGysin_compatible eB fN I r hr sN sC
    (refinedConeEmbedding_over_field g J d hd s) (firstCone_compatibleField f I s g J d hd)
    (p+d) (specializationToNormalCone s b ((p+d)+r) x)).symm
end
end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
