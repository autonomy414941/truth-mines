/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.ExpectedPureCone
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.SmoothFundamentalDimension
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.IntersectionPush
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.ZeroSectionBaseGysin
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.TripleExterior
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.ExteriorGysinCovariance
/-! # Fundamental class as the unit of the smooth Chow intersection -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.SmoothDiagonal
open ChangeAmbient ChowPush
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] NormalDeformation.centerNoetherian
universe u
variable {k : Type u} [Field k]
private theorem expected_fundamental_push {X T B : Scheme.{u}} (f : T ⟶ X)
    (I : X.IdealSheafData) (d : ℕ) (hI : LocallyRegularSequence I d)
    (s : T ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
    [AlgebraicGeometry.IsNoetherian T] [AlgebraicGeometry.IsNoetherian B] [IsIntegral B]
    (v : B ⟶ Spec (.of k)) [LocallyOfFiniteType v]
    (j : (I.comap f).subscheme ⟶ B) [IsIso j] (w : j ≫ v = (I.comap f).subschemeι ≫ s)
    (p n : ℤ) (hn : n=p+d) (a : degreeCycles (.ofField s) n) (ha : a.val=fundamentalCycle T)
    (b : degreeCycles (.ofField v) p) (hb : b.val=fundamentalCycle B) :
    properChowPushOver j v _ w p (gysinOnAt f I _ rfl d hI s p n hn (QuotientAddGroup.mk a)) =
      QuotientAddGroup.mk b := by
  subst n
  let J := I.comap f
  letI : IsIntegral J.subscheme := IsIntegral.of_isIso (inv j)
  have hy := ha ▸ a.property
  let vZ := fiberPullGradedCompatible j v (J.subschemeι ≫ s) w (pureDimension_openOverField j v) p p (by simp) b
  have hv : vZ.val=fundamentalCycle J.subscheme := by
    change fiberPullCycle j b.val = _
    rw [hb,fiberPullCycle_fundamental]
  have hz := hv ▸ vZ.property
  have hg := (mem_degreeCycles _ _ _).mp hz (genericPoint J.subscheme) (by rw [fundamentalCycle_of_integral]; simp)
  let := coneEmbedding_iso_of_integral_expected_dimension f I d hI s p hy hg
  have hgys := refinedGysin_fundamental f I d hI s p hy hz
  have he : a = ⟨fundamentalCycle T,hy⟩ := Subtype.ext ha
  rw [gysinOnAt_refl,he,hgys]
  exact (ZeroSection.iso_push_fundamental j v _ w p (hb ▸ b.property) hz).trans
    (congrArg (QuotientAddGroup.mk' _) (Subtype.ext hb.symm))

variable {X U : Scheme.{u}} (s : X ⟶ Spec (.of k)) (d : ℕ)
  [SmoothOfRelativeDimension d s] [IsSeparated s] [LocallyOfFiniteType s] [QuasiCompact s]
local notation "XX" => pullback s s
local notation "tX" => pullback.fst s s ≫ s
local notation "D" => pullback.diagonal s
local notation "I" => Scheme.Hom.ker (D)
variable [AlgebraicGeometry.IsNoetherian X]
local instance smoothIntersectionUnitNoeth1 : AlgebraicGeometry.IsNoetherian (XX) := noetherianOverField (tX)

/-- The unit candidate, the actual integral fundamental class in dimension d. -/
def smoothFundamentalClass : ChowGroup (.ofField s) (d:ℤ) :=
  QuotientAddGroup.mk (⟨fundamentalCycle X,smoothFundamental_degree s d⟩ : degreeCycles (.ofField s) (d:ℤ))

variable (u : U ⟶ X) [IsProper u] [IsIntegral U]
local notation "sU" => u ≫ s
local notation "sId" => 𝟙 X ≫ s
local notation "T" => pullback (sU) (sId)
local notation "tU" => pullback.fst (sU) (sId) ≫ (sU)
local notation "g" => pairTest s u (𝟙 X)
local notation "J" => Scheme.IdealSheafData.comap (I) (g)
local notation "iJ" => Scheme.IdealSheafData.subschemeι (J)
variable [AlgebraicGeometry.IsNoetherian U]
local instance smoothIntersectionUnitNoeth2 : AlgebraicGeometry.IsNoetherian (T) := noetherianOverField (tU)

private abbrev graphModel := pairCenterIso s u (𝟙 X) ≪≫ asIso (pullback.fst u (𝟙 X))
local notation "E" => graphModel s u
private theorem graph_over : (E).hom ≫ (sU) = (iJ) ≫ (tU) := by
  simpa [graphModel] using pairCenterIso_over s u (𝟙 X)
private theorem pair_over : (g) ≫ (tX) = (tU) := by simp [pairTest,pullback.map]
private instance graphProperPair : IsProper (g) :=
  MorphismProperty.pullbackMap (P:=(@IsProper : MorphismProperty Scheme.{u}))
    (inferInstanceAs (IsProper u)) (inferInstanceAs (IsProper (𝟙 X))) (rfl : (sU)=(sU)) (rfl : (sId)=(sId))
local notation "R" => locallyRegularSequence_diagonal s d
private def graphPull (p : ℤ) : ChowGroup (.ofField (tU)) (p+d) →+ ChowGroup (.ofField (sU)) p :=
  (properChowPushOver (E).hom (sU) _ (graph_over s u) p).comp
    (gysinOnAt (g) (I) (J) rfl d (R) (tU) p (p+d) rfl)
private theorem graph_covariance (p : ℤ) (x : ChowGroup (.ofField (tU)) (p+d)) :
    properChowPush u s p (graphPull s d u p x) =
    diagonalPull s d p (p+d) rfl (properChowPushOver (g) (tX) (tU) (pair_over s u) (p+d) x) := by
  let j := (E).hom ≫ u ≫ (D).toImage
  have hj : j ≫ (I).subschemeι = (iJ) ≫ (g) := by
    change ((E).hom ≫ u ≫ (D).toImage) ≫ (D).imageι = _
    simpa only [Category.assoc,Scheme.Hom.toImage_imageι,graphModel,Iso.trans_hom,asIso_hom] using
      pairCenter_diagonal s u (𝟙 X)
  exact proper_gysinOnAt_models (g) (𝟙 _) (g) (Category.comp_id _) (I) (I) (J)
    (Scheme.IdealSheafData.comap_id (I)).symm rfl d (R) (tX) (tU) (pair_over s u) (sU) s
    (E) (asIso (D).toImage).symm (graph_over s u) (image_over s) u rfl j hj (by simp [j]) p (p+d) rfl x

private theorem graph_exterior (p : ℤ) (a : ChowGroup (.ofField (sU)) p) (b : ChowGroup (.ofField (sId)) d) :
    intersectionAt s d p d p (p+d) rfl rfl (properChowPush u s p a) (properChowPush (𝟙 X) s d b) =
      properChowPush u s p (graphPull s d u p (chowExterior (sU) (sId) p d a b)) := by
  have H := chowExterior_proper_push (sU) (sId) s s u (𝟙 X) rfl rfl p d a b
  exact ((congrArg (diagonalPull s d p (p+d) rfl) H).symm).trans
    (graph_covariance s d u p _).symm

private def idFundamental : degreeCycles (.ofField (sId)) (d:ℤ) := ⟨fundamentalCycle X, by
  simpa only [Category.id_comp] using smoothFundamental_degree s d⟩
private theorem push_idFundamental : properChowPush (𝟙 X) s d (QuotientAddGroup.mk (idFundamental s d)) =
    smoothFundamentalClass s d :=
  ZeroSection.iso_push_fundamental (𝟙 X) s (sId) rfl (d:ℤ) (smoothFundamental_degree s d)
    (idFundamental s d).property

private theorem graph_fundamental (p : ℤ) (a : degreeCycles (.ofField (sU)) p) (ha : a.val=fundamentalCycle U) :
    graphPull s d u p (chowExterior (sU) (sId) p d (QuotientAddGroup.mk a)
      (QuotientAddGroup.mk (idFundamental s d))) = QuotientAddGroup.mk a := by
  rw [chowExterior_mk]
  apply expected_fundamental_push (g) (I) d (R) (tU) (sU) (E).hom (graph_over s u) p (p+d) rfl
  · change exteriorCycle (sU) (sId) a.val (fundamentalCycle X) = _
    rw [ha,exterior_fundamental_integral_left]
  · exact ha

/-- Graph calculation on an arbitrary integral proper support, not necessarily
smooth or geometrically integral. -/
theorem intersection_fundamental_proper (p : ℤ) (a : degreeCycles (.ofField (sU)) p)
    (ha : a.val=fundamentalCycle U) :
    intersectionAt s d p d p (p+d) rfl rfl (properChowPush u s p (QuotientAddGroup.mk a))
      (smoothFundamentalClass s d) = properChowPush u s p (QuotientAddGroup.mk a) := by
  rw [←push_idFundamental s d,graph_exterior,graph_fundamental s d u p a ha]
end
end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.SmoothDiagonal
