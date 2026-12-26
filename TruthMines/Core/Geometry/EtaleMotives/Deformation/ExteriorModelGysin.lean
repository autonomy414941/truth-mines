/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.ExteriorGysinCovariance

/-! # Exterior compatibility in geometric models of the inverse-image centres -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.ChangeAmbient
open ChowPush
@[expose] public noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] NormalDeformation.centerNoetherian
universe u
variable {k : Type u} [Field k] {X Y Z A : Scheme.{u}}
  (s : X ⟶ Spec (.of k)) (t : Y ⟶ Spec (.of k))
  [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y] [AlgebraicGeometry.IsNoetherian A]
  [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
  [LocallyOfFiniteType t] [QuasiCompact t] [IsSeparated t]
  (f : X ⟶ Z) (I : Z.IdealSheafData) (J : X.IdealSheafData) (hJ : J=I.comap f)
  (r : ℕ) (hr : LocallyRegularSequence I r)
  (a : A ⟶ Spec (.of k)) [LocallyOfFiniteType a] [QuasiCompact a]
  (h : X ⟶ A) (u : J.subscheme ⟶ A) [IsIso u] (hu : u = J.subschemeι≫h)
  (wu : u≫a = J.subschemeι≫s)
local notation "f₁" => pullback.fst s t
local notation "f₂" => pullback.snd s t
local notation "sW" => (f₁)≫s
local notation "aW" => pullback.fst a t≫a
local instance exteriorModelSourceNoeth : AlgebraicGeometry.IsNoetherian (pullback s t) := noetherianOverField (sW)
local instance exteriorModelTargetNoeth : AlgebraicGeometry.IsNoetherian (pullback a t) := noetherianOverField (aW)
variable (g : pullback s t ⟶ Z) (eg : g=pullback.fst s t ≫f)
local notation "K" => I.comap g
local notation "iK" => (K).subschemeι
variable (v : (I.comap g).subscheme ⟶ pullback a t) [IsProper v]
    (v₁ : v≫pullback.fst a t=(I.comap g).subschemeι≫pullback.fst s t≫h)
    (v₂ : v≫pullback.snd a t=(I.comap g).subschemeι≫pullback.snd s t)
    (wv : v≫pullback.fst a t≫a=(I.comap g).subschemeι≫pullback.fst s t≫s)
include eg hu v₁ v₂ in
/-- The map on the genuine product of the centre and the right-hand support
is determined by both projections. -/
theorem exteriorGysin_in_models (p q : ℤ) (x : ChowGroup (.ofField s) (p+r))
    (y : ChowGroup (.ofField t) q) :
    properChowPushOver v (aW) _ wv (p+q)
      (gysinOnAt g I _ rfl r hr (sW) (p+q) ((p+q)+r) rfl
        (exteriorAtField s t (p+r) q ((p+q)+r) (by omega) x y)) =
    chowExterior a t p q (properChowPushOver u a _ wu p
      (gysinOnAt f I J hJ r hr s p (p+r) rfl x)) y := by
  subst g
  subst J
  let ed := exteriorCenterIso s t f I
  let sA := (I.comap f).subschemeι≫s
  let sL := (I.comap ((f₁)≫f)).subschemeι≫(sW)
  let sM := pullback.fst sA t≫sA
  let := noetherianOverField sM
  let m := pullback.map sA t a t u (𝟙 Y) (𝟙 _) ((Category.comp_id _).trans wu.symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
  have : IsProper m := MorphismProperty.pullbackMap (P:=(@IsProper : MorphismProperty Scheme.{u}))
    (inferInstanceAs (IsProper u)) (inferInstanceAs (IsProper (𝟙 Y))) wu.symm (Category.id_comp _).symm
  have h₁ : m≫pullback.fst a t = pullback.fst sA t≫u := pullback.lift_fst ..
  have h₂ : m≫pullback.snd a t = pullback.snd sA t := (pullback.lift_snd ..).trans (Category.comp_id _)
  have he : ed.hom≫m = v := by
    apply pullback.hom_ext
    · rw [Category.assoc,h₁,v₁,exteriorCenterIso_fst_assoc,hu,testCenter_ambient_assoc]
    · rw [Category.assoc,h₂,v₂]
      exact (exteriorCenter_cartesian s t f I).isoPullback_hom_snd
  have hm : m≫(aW)=sM := by rw [←Category.assoc,h₁,Category.assoc,wu]
  let z := gysinOnAt ((f₁)≫f) I _ rfl r hr (sW) (p+q) ((p+q)+r) rfl
    (exteriorAtField s t (p+r) q ((p+q)+r) (by omega) x y)
  have sq := DFunLike.congr_fun (properSquare ed.hom m v (𝟙 _) (he.trans (Category.comp_id _).symm)
    sL sM (aW) (aW) (exteriorCenter_field s t f I) hm wv (Category.id_comp _) (p+q)) z
  have H := refinedGysin_exterior s t f I r hr p q x y
  have H' := chowExterior_proper_push sA t a t u (𝟙 Y) wu.symm (Category.id_comp _).symm p q
    (refinedGysin f I r hr s p x) y
  simp only [properChowPush_id,AddMonoidHom.id_apply,AddMonoidHom.comp_apply] at sq H'
  exact (sq.symm.trans (congrArg (properChowPushOver m (aW) sM hm (p+q)) H)).trans H'
include eg hu v₁ v₂ in
/-- The same exterior identity for the two named composite operators. -/
theorem exteriorGysin_evaluation (p q i n : ℤ) (hi : i=p+q) (hn : n=i+r)
    (G : ChowGroup (.ofField (sW)) n →+ ChowGroup (.ofField (aW)) i)
    (D : ChowGroup (.ofField s) (p+r) →+ ChowGroup (.ofField a) p)
    (hG : G=(properChowPushOver v (aW) _ wv i).comp (gysinOnAt g I _ rfl r hr (sW) i n hn))
    (hD : D=(properChowPushOver u a _ wu p).comp (gysinOnAt f I J hJ r hr s p (p+r) rfl))
    (x : ChowGroup (.ofField s) (p+r)) (y : ChowGroup (.ofField t) q) :
    G (exteriorAtField s t (p+r) q n (by omega) x y) = exteriorAtField a t p q i hi (D x) y := by
  subst i
  subst n
  subst G
  subst D
  exact exteriorGysin_in_models s t f I J hJ r hr a h u hu wu g eg v v₁ v₂ wv p q x y

end
end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.ChangeAmbient
