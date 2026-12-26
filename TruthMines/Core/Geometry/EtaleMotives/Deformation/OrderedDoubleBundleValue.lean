/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.RefinedSecondCone
/-! # Evaluate the two ordered pulls on the genuine iterated deformation -/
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
local notation "hB" => VectorTotalSpace.pureFibers _ d (pulledFrames g J d hd)
local notation "sB" => iB ≫ s
local notation "sN" => pB ≫ sB
local notation "sC" => globalConeInclusion (b) ≫ globalToOriginal (b) ≫ s
local notation "fB" => iB ≫ f
local notation "fN" => pB ≫ fB
local notation "fC" => eB ≫ fN
local notation "w" => testCenterMap pB fB I
local notation "sW" => (I.comap fB).subschemeι ≫ sB
local notation "sW'" => (I.comap fN).subschemeι ≫ sN
local notation "sO" => (I.comap fC).subschemeι ≫ sC
local notation "π" => pulledNormalProjection fN I r hr
local notation "π'" => pulledNormalProjection fC I r hr
local notation "u" => testBundleMap eB fN I r hr
local notation "hπ" => VectorTotalSpace.pureFibers _ r (pulledFrames fN I r hr)
theorem orderedDoubleBundle_value (p : ℤ) (x : ChowGroup (.ofField s) ((p+d)+r)) :
    chowFlatPull π sW' hπ (p+d)
      (fieldFlatChowPull w sW sW' (testCenter_field pB fB I sB) (testCenter_pure pB fB I hB)
        p (p+d) rfl (refinedGysin fB I r hr sB p
          (gysinOnAt g J _ rfl d hd s (p+r) ((p+d)+r) (by omega) x))) =
    properChowPushOver u (π ≫ sW') (π' ≫ sO)
      (testBundle_fieldCompatible eB fN I r hr sN sC (refinedConeEmbedding_over_field g J d hd s))
      ((p+d)+r) (coneClassInNormalBundle fC I r hr sC ((p+d)+r)
        (specializationToNormalCone s b ((p+d)+r) x)) := by
  rw [orderedGysin_firstCone]
  exact pull_proper_refined_cone eB fN I r hr sN sC (refinedConeEmbedding_over_field g J d hd s)
    (firstCone_compatibleField f I s g J d hd) (p+d) (specializationToNormalCone s b ((p+d)+r) x)
end
end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
