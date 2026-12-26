/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.RefinedFirstBundle
/-! # Changing the structure morphism in a proper test of a refined intersection -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
open ChangeAmbient ChowPush
@[expose] public noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k] {T S X : Scheme.{u}}
variable (g : T ⟶ S) [IsProper g] (f : S ⟶ X) (I : X.IdealSheafData)
variable (r : ℕ) (hr : LocallyRegularSequence I r)
variable (s : S ⟶ Spec (.of k)) [AlgebraicGeometry.IsNoetherian S] [AlgebraicGeometry.IsNoetherian T]
  [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
variable (t : T ⟶ Spec (.of k)) [LocallyOfFiniteType t] [QuasiCompact t] [IsSeparated t]
attribute [local instance] NormalDeformation.centerNoetherian NormalDeformation.bundleNoetherian
  ChangeAmbient.testCenter_proper
local notation "w" => testCenterMap g f I
local notation "i" => (I.comap f).subschemeι
local notation "j" => (I.comap (g ≫ f)).subschemeι
/-- Proper covariance with intrinsic source and target field structures.
Used when the source is a cone represented with its original structure map
and the target is a vector bundle over the same test. -/
theorem proper_refinedGysin_compatible (e : g ≫ s = t)
    (ew : w ≫ i ≫ s = j ≫ t) (p : ℤ) (a : ChowGroup (.ofField t) (p+r)) :
    properChowPushOver w (i ≫ s) (j ≫ t) ew p
        (refinedGysin (g ≫ f) I r hr t p a) =
      refinedGysin f I r hr s p (properChowPushOver g s t e (p+r) a) := by
  subst t
  exact refinedGysin_proper g f I r hr s p a
end
end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
