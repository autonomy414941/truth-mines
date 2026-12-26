/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.OrderedConeGeometry
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.VistoliIntrinsicPush
/-! # The unchanged specialization under reassociation of the scheme-theoretic test -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
open ChangeAmbient ChowPush
@[expose] public noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k] {S : Scheme.{u}} [AlgebraicGeometry.IsNoetherian S]
  (s : S ⟶ Spec (.of k)) [LocallyOfFiniteType s]
theorem specialization_compatible_push {V : Scheme.{u}} [AlgebraicGeometry.IsNoetherian V]
    (v : V ⟶ Spec (.of k)) [LocallyOfFiniteType v]
    {D F : S.IdealSheafData} (w : D=F)
    (i : globalNormalCone D ⟶ V) (j : globalNormalCone F ⟶ V) [IsProper i] [IsProper j]
    (hi : i ≫ v = globalConeInclusion D ≫ globalToOriginal D ≫ s)
    (hj : j ≫ v = globalConeInclusion F ≫ globalToOriginal F ≫ s)
    (he : i = eqToHom (congrArg globalNormalCone w) ≫ j)
    (p : ℤ) (x : ChowGroup (.ofField s) p) :
    properChowPushOver i v _ hi p (specializationToNormalCone s D p x) =
      properChowPushOver j v _ hj p (specializationToNormalCone s F p x) := by
  subst F
  simpa only [eqToHom_refl,Category.id_comp] using congrArg
    (fun q => q (specializationToNormalCone s D p x))
    (properPushOver_congr (by simpa using he) v _ hi hj p)
end
end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
