/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.RefinedGysinModel
/-! # Refined Gysin on a specified scheme-theoretic inverse image
Specifying the identical pulled ideal is useful for an iterated test:
both Gysin operators then take values on the very same scheme. -/
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.ChangeAmbient
open Projectivization VectorTotalSpace ChowPush
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {K : Type u} [Field K] {X Y Z : Scheme.{u}}
attribute [local instance] NormalDeformation.centerNoetherian NormalDeformation.bundleNoetherian
variable (f : Y ⟶ X) (I : X.IdealSheafData) (J : Y.IdealSheafData) (eJ : J = I.comap f)

def centerOn : J.subscheme ⟶ I.subscheme :=
  eqToHom (congrArg Scheme.IdealSheafData.subscheme eJ) ≫ centerMap f I
def coneOn : globalNormalCone J ⟶ globalNormalCone I :=
  eqToHom (congrArg globalNormalCone eJ) ≫ coneMap f I

section
variable (g : Z ⟶ Y)
theorem iterated_centerOn :
    centerMap g (I.comap f) ≫ centerMap f I =
      centerOn (g ≫ f) I ((I.comap f).comap g) (I.comap_comp g f).symm := by
  have z := congrArg (eqToHom (congrArg Scheme.IdealSheafData.subscheme (I.comap_comp g f).symm) ≫ ·)
    (testCenter_base g f I)
  simpa only [testCenterMap,centerOn,←Category.assoc,eqToHom_trans,eqToHom_refl,Category.id_comp] using z

theorem iterated_coneOn :
    coneMap g (I.comap f) ≫ coneMap f I =
      coneOn (g ≫ f) I ((I.comap f).comap g) (I.comap_comp g f).symm := by
  have z := congrArg (eqToHom (congrArg globalNormalCone (I.comap_comp g f).symm) ≫ ·)
    (testCone_base g f I)
  simpa only [testConeMap,coneOn,←Category.assoc,eqToHom_trans,eqToHom_refl,Category.id_comp] using z
end

variable (d : ℕ) (hd : LocallyRegularSequence I d)
variable (s : Y ⟶ Spec (.of K)) [_root_.AlgebraicGeometry.IsNoetherian Y] [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
/-- The same genuine Gysin homomorphism, transported only across equality of
the two defining ideal sheaves. In particular no model of the centre is
chosen up to a noncanonical isomorphism. -/
def gysinOn (p : ℤ) :
    ChowGroup (.ofField s) (p+d) →+ ChowGroup (.ofField (J.subschemeι ≫ s)) p := by
  subst J
  exact refinedGysin f I d hd s p

theorem gysinOn_refl (p : ℤ) : gysinOn f I _ rfl d hd s p = refinedGysin f I d hd s p := rfl

theorem flatPull_gysinOn_model (B : J.subscheme.Modules) (hb : HasLocalFrames B d)
    (b : VectorTotalSpace.total B d hb ⟶ VectorTotalSpace.total (conormalModule I) d (he I d hd))
    (cart : IsPullback b (projection B d hb) (bundleProjection I d hd) (centerOn f I J eJ))
    (j : globalNormalCone J ⟶ VectorTotalSpace.total B d hb) [IsProper j]
    (wj : j ≫ projection B d hb = normalConeToCenter J)
    (wb : j ≫ b = coneOn f I J eJ ≫ regularConeMap I d hd)
    (p : ℤ) (v : ChowGroup (.ofField s) (p+d)) :
    chowFlatPull (projection B d hb) (J.subschemeι ≫ s) (pureFibers B d hb) p (gysinOn f I J eJ d hd s p v) =
      properChowPushOver j (projection B d hb ≫ J.subschemeι ≫ s) ((globalConeInclusion J ≫ globalToOriginal J) ≫ s)
        (cone_field_of_over J s _ _ wj) (p+d) (specializationToNormalCone s J (p+d) v) := by
  subst J
  simp only [centerOn,coneOn,eqToHom_refl,Category.id_comp] at cart wb
  exact flatPull_refinedGysin_model f I d hd s B hb b cart j wj wb p v

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.ChangeAmbient
