/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.RefinedGysinCenter
/-! # Compatible degree indices for refined Gysin
The graded presentation uses only equality of integers and equality of ideal
sheaves. No change in grading or in the base scheme is implicit. -/
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.ChangeAmbient
open Projectivization VectorTotalSpace ChowPush
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {K : Type u} [Field K] {X Y : Scheme.{u}}
attribute [local instance] NormalDeformation.centerNoetherian NormalDeformation.bundleNoetherian
variable (f : Y ⟶ X) (I : X.IdealSheafData) (J : Y.IdealSheafData) (eJ : J = I.comap f)
variable (d : ℕ) (hd : LocallyRegularSequence I d)
variable (s : Y ⟶ Spec (.of K)) [_root_.AlgebraicGeometry.IsNoetherian Y] [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
/-- Refined pullback in compatible integral degrees. -/
def gysinOnAt (p t : ℤ) (ht : t=p+d) :
    ChowGroup (.ofField s) t →+ ChowGroup (.ofField (J.subschemeι ≫ s)) p := by
  subst t
  exact gysinOn f I J eJ d hd s p

@[simp] theorem gysinOnAt_refl (p : ℤ) :
    gysinOnAt f I _ rfl d hd s p (p+d) rfl = refinedGysin f I d hd s p := rfl

/-- In particular changing only the output index can be discharged by
transporting the result in the Chow group on the specified centre. -/
theorem cast_gysinOnAt (p q : ℤ) (e : p=q) (a : ChowGroup (.ofField s) (q+d)) :
    cast (congrArg (ChowGroup (.ofField (J.subschemeι ≫ s))) e)
      (gysinOnAt f I J eJ d hd s p (q+d) (congrArg (· + (d:ℤ)) e.symm) a) =
      gysinOn f I J eJ d hd s q a := by
  subst q
  rfl

theorem fieldFlat_gysinOn_model (B : J.subscheme.Modules) (hb : HasLocalFrames B d)
    (b : VectorTotalSpace.total B d hb ⟶ VectorTotalSpace.total (conormalModule I) d (he I d hd))
    (cart : IsPullback b (projection B d hb) (bundleProjection I d hd) (centerOn f I J eJ))
    (j : globalNormalCone J ⟶ VectorTotalSpace.total B d hb) [IsProper j]
    (wj : j ≫ projection B d hb = normalConeToCenter J)
    (wb : j ≫ b = coneOn f I J eJ ≫ regularConeMap I d hd)
    (p t : ℤ) (ht : t=p+d) (a : ChowGroup (.ofField s) t) :
    fieldFlatChowPull (projection B d hb) (J.subschemeι ≫ s) _ rfl (pureFibers B d hb) p t ht
        (gysinOnAt f I J eJ d hd s p t ht a) =
      properChowPushOver j (projection B d hb ≫ J.subschemeι ≫ s) ((globalConeInclusion J ≫ globalToOriginal J) ≫ s)
        (cone_field_of_over J s _ _ wj) t (specializationToNormalCone s J t a) := by
  subst t
  exact flatPull_gysinOn_model f I J eJ d hd s B hb b cart j wj wb p a

theorem fieldFlat_bundle_injective (B : Y.Modules) (hb : HasLocalFrames B d) (p t : ℤ) (ht : t=p+d) :
    Function.Injective (fieldFlatChowPull (projection B d hb) s _ rfl (pureFibers B d hb) p t ht) := by
  subst t
  exact (chowHomotopy B s d hb p).injective

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.ChangeAmbient
