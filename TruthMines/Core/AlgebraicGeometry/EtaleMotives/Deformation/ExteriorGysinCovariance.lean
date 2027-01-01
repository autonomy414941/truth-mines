/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.ExteriorGysin
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.RegularTestChange
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ExteriorProperPush
/-! # Proper covariance in an exterior test factor -/
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
open NormalDeformation NormalDeformation.ChangeAmbient ChowPush
@[expose] public noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k] {X Y B Z : Scheme.{u}}
 (s : X ⟶ Spec (.of k)) (t : Y ⟶ Spec (.of k)) (l : B ⟶ Y) (f : X ⟶ Z) (I : Z.IdealSheafData)
private abbrev exteriorRightMap {T : Scheme.{u}} (v : T ⟶ Spec (.of k)) :=
  pullback.map v (l≫t) v t (𝟙 T) l (𝟙 _) ((Category.comp_id _).trans (Category.id_comp _).symm)
    (Category.comp_id _)
@[reassoc] private theorem rightMap_fst {T : Scheme.{u}} (v : T ⟶ Spec (.of k)) :
    exteriorRightMap t l v ≫ pullback.fst v t = pullback.fst v (l≫t) :=
  (pullback.lift_fst ..).trans (Category.comp_id _)
@[reassoc] private theorem rightMap_snd {T : Scheme.{u}} (v : T ⟶ Spec (.of k)) :
    exteriorRightMap t l v ≫ pullback.snd v t = pullback.snd v (l≫t) ≫ l := pullback.lift_snd ..
private theorem rightMap_proper {T : Scheme.{u}} (v : T ⟶ Spec (.of k)) [IsProper l] :
    IsProper (exteriorRightMap t l v) :=
  MorphismProperty.pullbackMap (P:=(@IsProper : MorphismProperty Scheme.{u}))
    (inferInstanceAs (IsProper (𝟙 T))) (inferInstanceAs (IsProper l)) (Category.id_comp _).symm rfl
attribute [local instance] rightMap_proper
local notation "j" => pullback.fst s t
local notation "j'" => pullback.fst s (l≫t)
local notation "A" => I.comap f
local notation "K" => I.comap (j≫f)
local notation "L" => I.comap (j'≫f)
local notation "sA" => (A).subschemeι ≫ s
local notation "z" => exteriorRightMap t l s
local notation "m" => exteriorRightMap t l sA
local notation "e" => exteriorCenterIso s t f I
local notation "b" => exteriorCenterIso s (l≫t) f I
local notation "i" => (b).hom ≫ (m) ≫ (e).inv

@[reassoc] theorem exteriorCenterIso_snd :
    (e).hom ≫ pullback.snd sA t = (K).subschemeι ≫ pullback.snd s t :=
  (exteriorCenter_cartesian s t f I).isoPullback_hom_snd

@[reassoc] private theorem model_inverse_first :
    (e).inv ≫ (K).subschemeι ≫ j = pullback.fst sA t ≫ (A).subschemeι := by
  rw [←testCenter_ambient, ←exteriorCenterIso_fst_assoc s t f I, Iso.inv_hom_id_assoc]
@[reassoc] private theorem model_inverse_second :
    (e).inv ≫ (K).subschemeι ≫ pullback.snd s t = pullback.snd sA t := by
  rw [←exteriorCenterIso_snd, Iso.inv_hom_id_assoc]
private theorem exterior_compare_ambient :
    (i) ≫ (K).subschemeι = (L).subschemeι ≫ (z) := by
  apply pullback.hom_ext
  · simp only [Category.assoc,model_inverse_first,rightMap_fst,rightMap_fst_assoc,
    exteriorCenterIso_fst_assoc,testCenter_ambient]
  · simp only [Category.assoc,model_inverse_second,rightMap_snd,exteriorCenterIso_snd_assoc]

variable [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
  [LocallyOfFiniteType t] [QuasiCompact t] [IsSeparated t]
  [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian Y]
attribute [local instance] NormalDeformation.centerNoetherian
local instance exteriorGysinCovarianceNoeth1 : _root_.AlgebraicGeometry.IsNoetherian (pullback s t) := noetherianOverField (j ≫ s)
local instance exteriorGysinCovarianceNoeth2 : _root_.AlgebraicGeometry.IsNoetherian (pullback sA t) := noetherianOverField (pullback.fst sA t ≫ sA)

/-- Refined Gysin for the left-factor test, viewed on its canonical product centre. -/
def exteriorTestGysin (r : ℕ) (hr : LocallyRegularSequence I r) (p n : ℤ) (hn : n=p+r) :
    ChowGroup (.ofField (j ≫ s)) n →+ ChowGroup (.ofField (pullback.fst sA t ≫ sA)) p :=
  (properChowPushOver (e).hom _ _ (exteriorCenter_field s t f I) p).comp
    (gysinOnAt (j ≫ f) I _ rfl r hr (j ≫ s) p n hn)

variable [IsProper l]
variable [_root_.AlgebraicGeometry.IsNoetherian B]
local instance exteriorGysinCovarianceNoeth3 : _root_.AlgebraicGeometry.IsNoetherian (pullback s (l≫t)) := noetherianOverField (j' ≫ s)
local instance exteriorGysinCovarianceNoeth4 : _root_.AlgebraicGeometry.IsNoetherian (pullback sA (l≫t)) := noetherianOverField (pullback.fst sA (l≫t) ≫ sA)
private theorem rightMap_field {T : Scheme.{u}} (v : T ⟶ Spec (.of k)) :
    exteriorRightMap t l v ≫ pullback.fst v t ≫ v = pullback.fst v (l≫t) ≫ v :=
  rightMap_fst_assoc t l v _

private theorem exteriorTestGysin_right_proper (r : ℕ) (hr : LocallyRegularSequence I r)
    (p n : ℤ) (hn : n=p+r) (x : ChowGroup (.ofField (j'≫s)) n) :
    properChowPushOver (m) (pullback.fst sA t ≫ sA) (pullback.fst sA (l≫t) ≫ sA)
      (rightMap_field t l sA) p (exteriorTestGysin s (l≫t) f I r hr p n hn x) =
    exteriorTestGysin s t f I r hr p n hn
      (properChowPushOver (z) (j≫s) (j'≫s) (rightMap_field t l s) n x) := by
  have hv : (z) ≫ j ≫ f = j' ≫ f := rightMap_fst_assoc t l s f
  have hw : (b).hom ≫ (m) = (i) ≫ (e).hom := by simp
  exact proper_gysinOnAt_models (z) (j≫f) (j'≫f) hv I (K) (L) rfl rfl r hr
    (j≫s) (j'≫s) (rightMap_field t l s) (pullback.fst sA (l≫t) ≫ sA)
    (pullback.fst sA t ≫ sA) (b) (e) (exteriorCenter_field s (l≫t) f I)
    (exteriorCenter_field s t f I) (m) (rightMap_field t l sA) (i)
    (exterior_compare_ambient s t l f I) hw p n hn x

private theorem exteriorAt_right_proper {T : Scheme.{u}} (v : T ⟶ Spec (.of k))
    [LocallyOfFiniteType v] [QuasiCompact v] [_root_.AlgebraicGeometry.IsNoetherian T]
    (p q n : ℤ) (hn : n=p+q) (x : ChowGroup (.ofField v) p)
    (y : ChowGroup (.ofField (l≫t)) q) :
    let := noetherianOverField (pullback.fst v t ≫ v)
    let := noetherianOverField (pullback.fst v (l≫t) ≫ v)
    properChowPushOver (exteriorRightMap t l v) (pullback.fst v t ≫ v)
      (pullback.fst v (l≫t) ≫ v) (rightMap_field t l v) n
      (exteriorAtField v (l≫t) p q n hn x y) =
    exteriorAtField v t p q n hn x (properChowPush l t q y) := by
  subst n
  let := noetherianOverField (pullback.fst v t ≫ v)
  let := noetherianOverField (pullback.fst v (l≫t) ≫ v)
  have h := chowExterior_proper_push v (l≫t) v t (𝟙 _) l (Category.id_comp _).symm rfl p q x y
  simpa only [exteriorAtField,properChowPush_id,AddMonoidHom.id_apply] using h

omit [QuasiCompact t] [IsSeparated t] in
theorem pushPointClosure (y : Y) (q : ℤ) (hy : (CycleDimensionFunction.ofField t).dim y = q) :
    let W := pointClosure Y y
    let g := W.inclusion ≫ t
    have hg : (CycleDimensionFunction.ofField g).dim (genericPoint W.carrier) = q := by
      change (CycleDimensionFunction.ofField (W.inclusion ≫ t)).dim _ = _
      rw [← ofField_onClosed W.inclusion t]
      change (CycleDimensionFunction.ofField t).dim ((pointClosure Y y).inclusion (genericPoint _)) = _
      rwa [pointClosure_generic]
    properChowPush W.inclusion t q (integralFundamentalClass (.ofField g) q hg) =
      (QuotientAddGroup.mk' _) ⟨pointBasisOne Y y,pointBasisOne_mem_degree _ _ _ hy⟩ := by
  dsimp only
  unfold integralFundamentalClass
  rw [properChowPush_mk]
  apply congrArg (QuotientAddGroup.mk' _)
  apply Subtype.ext
  change nativePushHom (pointClosure Y y).inclusion _ _ (fundamentalCycle _) = pointBasisOne Y y
  rw [fundamentalCycle_eq_pointBasisOne,push_pointBasisOne,field_mapCoeff_eq_residueDegree,
    residueDegree_of_surjective_stalk,one_smul,pointClosure_generic]

private theorem exteriorGysin_proper_fundamental [IsIntegral B]
    (r : ℕ) (hr : LocallyRegularSequence I r) (p : ℤ)
    (x : ChowGroup (.ofField s) (p+r)) :
    let q := (genericFieldDimension (l≫t) : ℤ)
    let y := integralFundamentalClass (.ofField (l≫t)) q rfl
    exteriorTestGysin s t f I r hr (p+q) ((p+q)+r) rfl
      (exteriorAtField s t (p+r) q ((p+q)+r) (by omega) x (properChowPush l t q y)) =
    chowExterior sA t p q (refinedGysin f I r hr s p x) (properChowPush l t q y) := by
  let q : ℤ := genericFieldDimension (l≫t)
  let y := integralFundamentalClass (.ofField (l≫t)) q rfl
  let xn := exteriorAtField s (l≫t) (p+r) q ((p+q)+r) (by omega) x y
  have h1 := exteriorAt_right_proper t l s (p+r) q ((p+q)+r) (by omega) x y
  have h2 := exteriorTestGysin_right_proper s t l f I r hr (p+q) ((p+q)+r) rfl xn
  have h3 := refinedGysin_integralExterior s (l≫t) f I r hr p x
  have h4 := exteriorAt_right_proper t l sA p q (p+q) rfl (refinedGysin f I r hr s p x) y
  change exteriorTestGysin s (l≫t) f I r hr (p+q) ((p+q)+r) rfl xn =
    chowExterior sA (l≫t) p q (refinedGysin f I r hr s p x) y at h3
  change _ = chowExterior sA t p q (refinedGysin f I r hr s p x) (properChowPush l t q y)
  rw [←h1,←h2,h3]
  exact h4

omit [IsSeparated s] [IsSeparated t] in
private def gradedExteriorAtRight (p q n : ℤ) (hn : n=p+q)
    (x : ChowGroup (.ofField s) p) : ChowGroup (.ofField t) q →+ ChowGroup (.ofField (j≫s)) n := by
  subst n
  exact chowExterior s t p q x

omit [IsSeparated s] [IsSeparated t] in
private theorem gradedExteriorAtRight_apply (p q n : ℤ) (hn : n=p+q)
    (x : ChowGroup (.ofField s) p) (y : ChowGroup (.ofField t) q) :
    gradedExteriorAtRight s t p q n hn x y = exteriorAtField s t p q n hn x y := by subst n; rfl

/-- Exterior product with any integral-coefficient Chow class, not only a
fundamental class, commutes with the left-factor refined Gysin homomorphism. -/
theorem refinedGysin_exterior (r : ℕ) (hr : LocallyRegularSequence I r) (p q : ℤ)
    (x : ChowGroup (.ofField s) (p+r)) (y : ChowGroup (.ofField t) q) :
    exteriorTestGysin s t f I r hr (p+q) ((p+q)+r) rfl
      (exteriorAtField s t (p+r) q ((p+q)+r) (by omega) x y) =
    chowExterior sA t p q (refinedGysin f I r hr s p x) y := by
  let F := (exteriorTestGysin s t f I r hr (p+q) ((p+q)+r) rfl).comp
    (gradedExteriorAtRight s t (p+r) q ((p+q)+r) (by omega) x)
  let G := chowExterior sA t p q (refinedGysin f I r hr s p x)
  have H : F = G := by
    apply ChowGroup.hom_ext
    intro c
    refine DFunLike.congr_fun (degreeHom_ext_on_points (.ofField t) q
      (F.comp (QuotientAddGroup.mk' _)) (G.comp (QuotientAddGroup.mk' _)) ?_) c
    intro v hv
    let W := pointClosure Y v
    let inclW := W.inclusion
    have heqDim : (genericFieldDimension (inclW≫t) : ℤ) = q := by
      change (CycleDimensionFunction.ofField (W.inclusion ≫ t)).dim (genericPoint W.carrier) = q
      rw [← ofField_onClosed W.inclusion t]
      change (CycleDimensionFunction.ofField t).dim ((pointClosure Y v).inclusion (genericPoint _)) = _
      rwa [pointClosure_generic]
    have hpoint := pushPointClosure t v q hv
    subst heqDim
    simp only [F,G,AddMonoidHom.comp_apply,gradedExteriorAtRight_apply]
    exact (by
      change exteriorTestGysin s t f I r hr _ _ rfl
        (exteriorAtField s t (p+r) _ _ (by omega) x _) = chowExterior sA t p _ _ _
      rw [←hpoint]
      exact exteriorGysin_proper_fundamental s t inclW f I r hr p x)
  simpa only [F,G,AddMonoidHom.comp_apply,gradedExteriorAtRight_apply] using DFunLike.congr_fun H y

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives
