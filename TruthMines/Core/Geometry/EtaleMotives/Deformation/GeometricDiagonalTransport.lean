/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.DiagonalChowIntersection
/-! # Direct image of the refined diagonal on an identified test centre -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.SmoothDiagonal
open ChangeAmbient ChowPush
@[expose] public noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] NormalDeformation.centerNoetherian
universe u
variable {k : Type u} [Field k]

/-- The covariance calculation for any regular closed ideal, before putting
in the (potentially large) diagonal and its product model. -/
private theorem mappedCenter {Y T : Scheme.{u}} (I : Y.IdealSheafData) (q : T ⟶ Y)
    [IsProper q] (n : ℕ) (R : LocallyRegularSequence I n)
    [AlgebraicGeometry.IsNoetherian Y] [AlgebraicGeometry.IsNoetherian T]
    (l : Y ⟶ Spec (.of k)) [LocallyOfFiniteType l] [QuasiCompact l] [IsSeparated l]
    (v : T ⟶ Spec (.of k)) [LocallyOfFiniteType v] [QuasiCompact v] [IsSeparated v]
    (hv : q ≫ l = v) (p : ℤ) (x : ChowGroup (.ofField v) (p+n)) :
    properChowPushOver (ChangeAmbient.centerMap q I) (I.subschemeι ≫ l) ((I.comap q).subschemeι ≫ v)
      (by rw [←Category.assoc,←(centerCartesian q I).w,Category.assoc,hv]) p (refinedGysin q I n R v p x) =
    gysinOnAt (𝟙 Y) I I I.comap_id.symm n R l p (p+n) rfl (properChowPushOver q l v hv (p+n) x) := by
  have hj : ChangeAmbient.centerMap q I ≫ I.subschemeι ≫ l=(I.comap q).subschemeι ≫ v := by
    rw [←Category.assoc,←(centerCartesian q I).w,Category.assoc,hv]
  have e := proper_gysinOn q (𝟙 Y) q (Category.comp_id q) I I (I.comap q) I.comap_id.symm rfl n R
    l v hv (ChangeAmbient.centerMap q I) (centerCartesian q I).w.symm hj p x
  simpa only [gysinOnAt,gysinOn_refl] using e

variable {X T : Scheme.{u}} (s : X ⟶ Spec (.of k)) (d : ℕ)
  [SmoothOfRelativeDimension d s] [IsSeparated s] [LocallyOfFiniteType s] [QuasiCompact s]
  [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian T]
local notation "XX" => pullback s s
local notation "sXX" => pullback.fst s s≫s
local notation "δ" => pullback.diagonal s
local notation "I" => Scheme.Hom.ker (δ)
local instance transportPairNoeth : AlgebraicGeometry.IsNoetherian (XX) := noetherianOverField (sXX)
variable (q : T ⟶ pullback s s) [IsProper q] (v : T ⟶ Spec (.of k)) [LocallyOfFiniteType v]
  [QuasiCompact v] [IsSeparated v] (hv : q≫pullback.fst s s≫s=v)
local notation "J" => (I).comap q
local notation "R" => locallyRegularSequence_diagonal s d
/-- If the identified test centre maps to X by the actual first coordinate,
direct image recovers the ordinary diagonal pull. The test need only be proper. -/
theorem diagonalPull_testCentre (u : (J).subscheme ⟶ X) [IsProper u]
    (hu : u≫s=(J).subschemeι≫v)
    (e : ChangeAmbient.centerMap q (I) ≫ inv (δ).toImage = u)
    (p : ℤ) (x : ChowGroup (.ofField v) (p+d)) :
    properChowPushOver u s _ hu p (refinedGysin q (I) d (R) v p x) =
    diagonalPull s d p (p+d) rfl (properChowPushOver q (sXX) v hv (p+d) x) := by
  let j := ChangeAmbient.centerMap q (I)
  let g := inv (δ).toImage
  have hj : j≫(I).subschemeι≫(sXX)=(J).subschemeι≫v := by
    rw [←Category.assoc,←(centerCartesian q (I)).w,Category.assoc,hv]
  have comp := DFunLike.congr_fun (properSquare j g u (𝟙 X)
    (e.trans (Category.comp_id _).symm) ((J).subschemeι≫v) ((I).subschemeι≫(sXX)) s s
    hj (image_over s) hu (Category.id_comp _) p) (refinedGysin q (I) d (R) v p x)
  simp only [AddMonoidHom.comp_apply,properChowPush_id,AddMonoidHom.id_apply] at comp
  exact comp.symm.trans (congrArg (properChowPushOver g s _ (image_over s) p)
    (mappedCenter (I) q d (R) (sXX) v hv p x))
end
end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.SmoothDiagonal
