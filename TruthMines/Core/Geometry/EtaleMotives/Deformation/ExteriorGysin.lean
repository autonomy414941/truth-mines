/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.FlatRefinedGysin
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.ProperRefinedGysin
public import TruthMines.Core.Geometry.EtaleMotives.ProjectiveChowProjection
public import TruthMines.Core.Geometry.EtaleMotives.IntegralExteriorFiber
public import TruthMines.Core.Geometry.EtaleMotives.ChowExterior
public import TruthMines.Core.Geometry.EtaleMotives.RelativeProjectiveLine

/-! # Refined intersection on a product with an integral scheme

For an arbitrary separated integral finite-type scheme Y over a field, not necessarily
geometrically integral, exterior product with [Y] commutes with refined Gysin for any
test of a regular closed immersion. Both sides land in the honest product of the tested
centre with Y, including nonreduced fibres. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.Geometry.EtaleMotives
@[expose] public noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
universe u
variable {k : Type u} [Field k] {X Y : Scheme.{u}}
  (s : X ⟶ Spec (.of k)) (t : Y ⟶ Spec (.of k))

open NormalDeformation NormalDeformation.ChangeAmbient
variable {Z : Scheme.{u}} (f : X ⟶ Z) (I : Z.IdealSheafData)
local notation "j" => pullback.fst s t
local notation "J" => I.comap f
local notation "L" => I.comap (j ≫ f)
local notation "w" => testCenterMap j f I

/-- This is the product of the actual inverse-image centre and the second factor. -/
theorem exteriorCenter_cartesian :
    IsPullback w ((L).subschemeι ≫ pullback.snd s t) ((J).subschemeι ≫ s) t :=
  ((testCenter_cartesian j f I).paste_horiz (IsPullback.of_hasPullback s t).flip).flip

def exteriorCenterIso :
    (L).subscheme ≅ pullback ((J).subschemeι ≫ s) t :=
  (exteriorCenter_cartesian s t f I).isoPullback

@[reassoc] theorem exteriorCenterIso_fst :
    (exteriorCenterIso s t f I).hom ≫ pullback.fst _ _ = w :=
  (exteriorCenter_cartesian s t f I).isoPullback_hom_fst

variable [LocallyOfFiniteType s] [QuasiCompact s] [LocallyOfFiniteType t] [QuasiCompact t]
  [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]
  [AlgebraicGeometry.IsNoetherian (pullback s t)]
/-- The graded Chow exterior product with an integral whole factor retains the actual
fiber multiplicities, even if scalar extension destroys geometric integrality. -/
private theorem chowExterior_integralRight_flat [IsIntegral Y] (r : ℕ)
    (hr : FibersOfPureDimension (pullback.fst s t) r) (p : ℤ)
    (v : degreeCycles (.ofField t) (r:ℤ)) (hv : v.val = fundamentalCycle Y)
    (x : ChowGroup (.ofField s) p) :
    chowExterior s t p (r:ℤ) x ((QuotientAddGroup.mk' _) v) =
      chowFlatPull (pullback.fst s t) s hr p x := by
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  rw [chowExterior_mk, chowFlatPull_mk]
  apply congrArg
  apply Subtype.ext
  change exteriorCycle s t a.val v.val = fiberPullCycle (pullback.fst s t) a.val
  rw [hv, fiberPullCycle_eq_exterior_fundamental s t]

/-- No geometric integrality assumption is necessary for the fibre dimension. -/
theorem integral_projection_pure [IsIntegral Y] :
    FibersOfPureDimension (pullback.fst s t) (genericFieldDimension t) := by
  apply ChowPush.pureDimension_of_cartesian (IsPullback.of_hasPullback s t).flip
  apply fibersOfPureDimension_fieldStructure
  intro η
  have h : η.val = genericPoint Y := by simpa [genericPoints_eq_singleton] using η.prop
  change (CycleDimensionFunction.ofField t).dim η.val = _
  rw [h]
  rfl


/-- Uses the established integral fundamental class, without any extra input. -/
theorem chowExterior_integral_fundamental [IsIntegral Y] (p : ℤ)
    (x : ChowGroup (.ofField s) p) :
    chowExterior s t p _ x (ChowPush.integralFundamentalClass (.ofField t) (genericFieldDimension t) rfl) =
      chowFlatPull (pullback.fst s t) s (integral_projection_pure s t) p x := by
  unfold ChowPush.integralFundamentalClass
  exact chowExterior_integralRight_flat s t _ _ p _ rfl x


open ChowPush
set_option backward.isDefEq.respectTransparency.types false in
private theorem exterior_flat_model {D E W : Scheme.{u}}
    [AlgebraicGeometry.IsNoetherian D] [AlgebraicGeometry.IsNoetherian E]
    [AlgebraicGeometry.IsNoetherian W]
    (e : D ≅ E) (q : D ⟶ W) (t : E ⟶ W) (hq : e.hom ≫ t = q)
    [Flat q] [Flat t] [LocallyOfFiniteType q] [LocallyOfFiniteType t]
    [QuasiCompact q] [QuasiCompact t]
    (v : W ⟶ Spec (.of k)) [LocallyOfFiniteType v]
    (z : D ⟶ Spec (.of k)) [LocallyOfFiniteType z] (hz : q ≫ v = z)
    (he : e.hom ≫ t ≫ v = z) {d : ℕ}
    (hd : FibersOfPureDimension q d) (hd' : FibersOfPureDimension t d)
    (p : ℤ) (x : ChowGroup (.ofField v) p) :
    properChowPushOver e.hom (t ≫ v) z he (p+d)
       (fieldFlatChowPull q v z hz hd p (p+d) rfl x) =
    chowFlatPull t v hd' p x := by
  subst z
  have sq : IsPullback e.hom q t (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨hq.trans (Category.comp_id _).symm⟩
  have F := DFunLike.congr_fun
    (properFlatOver e.hom q t (𝟙 _) sq v v (Category.id_comp _) he hd hd' p) x
  have E : fieldFlatChowPull q v (q ≫ v) rfl hd p (p+d) rfl = chowFlatPull q v hd p := by
    apply AddMonoidHom.ext
    intro b
    obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective _ b
    rfl
  rw [E]
  simpa only [AddMonoidHom.comp_apply,properChowPush_id,AddMonoidHom.id_apply] using F

set_option backward.isDefEq.respectTransparency.types false in
def exteriorAtField (p q n : ℤ) (hn : n=p+q)
    (x : ChowGroup (.ofField s) p) (y : ChowGroup (.ofField t) q) :
    ChowGroup (.ofField (j ≫ s)) n := by
  subst n
  exact chowExterior s t p q x y

local notation "dY" => genericFieldDimension t
local notation "Yc" => ChowPush.integralFundamentalClass (.ofField t) (dY : ℤ) rfl
set_option backward.isDefEq.respectTransparency.types false in
private theorem integralExterior_fieldFlat [IsIntegral Y] (p n : ℤ) (hn : n=p+dY)
    (x : ChowGroup (.ofField s) p) :
    exteriorAtField s t p dY n hn x Yc =
    fieldFlatChowPull j s _ rfl (integral_projection_pure s t) p n hn x := by
  subst n
  change chowExterior s t p dY x Yc = _
  rw [chowExterior_integral_fundamental]
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  rfl

attribute [local instance] NormalDeformation.centerNoetherian testCenter_flat testCenter_lft testCenter_qc
local notation "sA" => (J).subschemeι ≫ s
local notation "sL" => (L).subschemeι ≫ j ≫ s
local notation "jA" => pullback.fst sA t
local notation "ex" => exteriorCenterIso s t f I
local instance : AlgebraicGeometry.IsNoetherian (pullback sA t) :=
  noetherianOverField (jA ≫ sA)
theorem exteriorCenter_field : (ex).hom ≫ jA ≫ sA = sL := by
  rw [exteriorCenterIso_fst_assoc, testCenter_field]

set_option backward.isDefEq.respectTransparency.types false in
theorem refinedGysin_integralExterior [IsSeparated s] [IsSeparated t] [IsIntegral Y]
    (r : ℕ) (h : LocallyRegularSequence I r) (p : ℤ) (x : ChowGroup (.ofField s) (p+r)) :
    properChowPushOver (ex).hom (jA ≫ sA) sL (exteriorCenter_field s t f I) (p+dY)
      (refinedGysin (j≫f) I r h (j≫s) (p+dY)
        (exteriorAtField s t (p+r) dY ((p+dY)+r) (by omega) x Yc)) =
    chowExterior sA t p dY (refinedGysin f I r h s p x) Yc := by
  rw [integralExterior_fieldFlat, ←refinedGysin_flat,
    chowExterior_integral_fundamental]
  exact exterior_flat_model (ex) w jA (exteriorCenterIso_fst s t f I)
    sA sL (testCenter_field j f I s) (exteriorCenter_field s t f I) _ _ p _

end
end TruthMines.Core.Geometry.EtaleMotives
