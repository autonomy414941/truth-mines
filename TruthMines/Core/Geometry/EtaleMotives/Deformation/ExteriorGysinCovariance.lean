/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.ExteriorGysin
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.RegularTestChange
public import TruthMines.Core.Geometry.EtaleMotives.ExteriorProperPush
/-! # Proper covariance in an exterior test factor -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.Geometry.EtaleMotives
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
  [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]
attribute [local instance] NormalDeformation.centerNoetherian
local instance : AlgebraicGeometry.IsNoetherian (pullback s t) := noetherianOverField (j ≫ s)
local instance : AlgebraicGeometry.IsNoetherian (pullback sA t) := noetherianOverField (pullback.fst sA t ≫ sA)

/-- Refined Gysin for the left-factor test, viewed on its canonical product centre. -/
def exteriorTestGysin (r : ℕ) (hr : LocallyRegularSequence I r) (p n : ℤ) (hn : n=p+r) :
    ChowGroup (.ofField (j ≫ s)) n →+ ChowGroup (.ofField (pullback.fst sA t ≫ sA)) p :=
  (properChowPushOver (e).hom _ _ (exteriorCenter_field s t f I) p).comp
    (gysinOnAt (j ≫ f) I _ rfl r hr (j ≫ s) p n hn)

variable [IsProper l]
variable [AlgebraicGeometry.IsNoetherian B]
local instance : AlgebraicGeometry.IsNoetherian (pullback s (l≫t)) := noetherianOverField (j' ≫ s)
local instance : AlgebraicGeometry.IsNoetherian (pullback sA (l≫t)) := noetherianOverField (pullback.fst sA (l≫t) ≫ sA)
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

end
end TruthMines.Core.Geometry.EtaleMotives
