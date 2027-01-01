/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre.RefinedFiniteSquare
public import TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre.AffineChartMoments
public import TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre.PureConeCompletion
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.RefinedGysin
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.PureConeFundamental

/-! # Fulton moments after embedding the actual projective cone into the normal bundle completion -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TruthMines.Core.AlgebraicGeometry.EtaleMotives ProjectiveSpace Projectivization Projectivization.Relative NormalDeformation
namespace TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
universe u
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts
variable {X Y : Scheme.{u}} (f : Y ⟶ X) (I : X.IdealSheafData) (c : ℕ) (h : LocallyRegularSequence I c)
variable {K : Type u} [Field K] (s : Y ⟶ Spec (.of K)) [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
variable [IsAffineHom (pullback.diagonal (terminal.from I.subscheme))]
local notation "J" => I.comap f
local notation "g" => ChangeAmbient.centerMap f I
local notation "E" => conormalModule I
local notation "hE" => he I c h
local notation "F" => pulledConormal f I
local notation "hF" => pulledFrames f I c h
local notation "q" => pulledNormalProjection f I c h
local notation "π" => VectorTotalSpace.completionProjection F c hF
local notation "p" => exceptionalToOldCenter J
local notation "γ" => completedRefinedCone f I c h
local notation "sZ" => (J).subschemeι ≫ s
local notation "sP" => π ≫ sZ
local notation "sD" => p ≫ sZ
local notation "sV" => q ≫ sZ
local notation "sC" => globalConeInclusion J ≫ globalToOriginal J ≫ s
local notation "A" => VectorTotalSpace.augmented F
local notation "ha" => VectorTotalSpace.augmented_hasLocalFrames F c hF
local notation "H" => isPolarizedBundle A c ha sZ
local notation "M" => twist A (c+1) ha 1
local notation "hM" => IsPolarizedBundle.rankOne c K π sZ M H
local notation "U" => pulledFiniteOpen g E c hE
local notation "o" => coneInExceptional J
local notation "v" => refinedConeEmbedding f I c h
local notation "T" => Graded.cap sP hM
local notation "C" => chowChernFamily F sZ c hF
local notation "P" => Graded.push π sZ sP rfl

/-- Each moment of the pushed projective cone is the corresponding intrinsic
Segre moment of the scheme-theoretic inverse image. -/
theorem pushed_normal_cone_moment (i : ℕ) :
    letI := noetherianOverField s
    letI := noetherianOverField sZ
    letI : (J).subscheme.IsSeparated := ⟨by rw [←terminal.comp_from sZ]; infer_instance⟩
    letI := completionProper J
    letI : IsProper π := ((H).proper_flat _ _ _ _ _).1
    letI := noetherianOverField sP
    letI := noetherianOverField sD
    letI := completedRefinedCone_proper f I c h s
    ∀ e : γ ≫ sP = sD,
      P (Columns.rep T i (Graded.push γ sP sD e (fieldFundamentalFamily sD))) = geometricSegreMoment J s i := by
  let := noetherianOverField s
  let := noetherianOverField sZ
  let : (J).subscheme.IsSeparated := ⟨by rw [←terminal.comp_from sZ]; infer_instance⟩
  let := completionProper J
  let : IsProper π := ((H).proper_flat _ _ _ _ _).1
  let := noetherianOverField sP
  let := noetherianOverField sD
  let := completedRefinedCone_proper f I c h s
  intro e
  rw [Columns.rep_apply,←pushCapIterate γ sP sD e hM (completionHyperplane_isLine J)
    (completedRefinedCone_hyperplane f I c h) (fieldFundamentalFamily sD) i,
    Graded.push_comp]
  simp only [completedRefinedCone_toCenter]
  rfl

omit [IsAffineHom (pullback.diagonal (terminal.from I.subscheme))] in
/-- Open/proper base change recovers exactly the pushed intrinsic cone
on the normal bundle, not merely a cycle with the same image on the base. -/
theorem finite_restriction_pushed_cone :
    letI := noetherianOverField s
    letI := noetherianOverField sZ
    letI := completionProper J
    letI : IsProper π := ((H).proper_flat _ _ _ _ _).1
    letI := noetherianOverField sP
    letI := noetherianOverField sV
    letI := noetherianOverField sD
    letI := noetherianOverField sC
    letI := completedRefinedCone_proper f I c h s
    ∀ e : γ ≫ sP = sD, ∀ eu : U ≫ sP = sV,
      Graded.restrict U sP sV eu (Graded.push γ sP sD e (fieldFundamentalFamily sD)) =
        Graded.push v sV sC (refinedConeEmbedding_over_field f I c h s) (fieldFundamentalFamily sC) := by
  let := noetherianOverField s
  let := noetherianOverField sZ
  let := completionProper J
  let : IsProper π := ((H).proper_flat _ _ _ _ _).1
  let := noetherianOverField sP
  let := noetherianOverField sV
  let := noetherianOverField sD
  let := noetherianOverField sC
  let := completedRefinedCone_proper f I c h s
  intro e eu
  have eo : o ≫ sD = sC := by
    rw [←Category.assoc,coneInExceptional_overCenter,←Category.assoc,normalConeToCenter_ambient,Category.assoc]
  let ho := pureDimension_openOverField o sD
  have Sq := Graded.proper_flat_square (completedRefinedCone_finite_cartesian f I c h) sP sV eu sD e sC
    (refinedConeEmbedding_over_field f I c h s) eo (pureDimension_openOverField U sP) ho
    (fieldFundamentalFamily sD)
  have pullFund (V Z : Scheme.{u}) (j : V ⟶ Z) [IsOpenImmersion j]
      (s₁ : Z ⟶ Spec (.of K)) [LocallyOfFiniteType s₁] [QuasiCompact s₁]
      (s₂ : V ⟶ Spec (.of K)) [LocallyOfFiniteType s₂] [QuasiCompact s₂]
      (e₀ : j ≫ s₁ = s₂) [AlgebraicGeometry.IsNoetherian V] [AlgebraicGeometry.IsNoetherian Z] :
      Graded.pull j s₁ s₂ e₀ (pureDimension_openOverField j s₁) (fieldFundamentalFamily s₁) = fieldFundamentalFamily s₂ := by
    subst s₂
    exact flatPull_fundamentalFamily j s₁ _
  rw [pullFund _ _ o sD sC eo] at Sq
  exact Sq.symm
end TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
end
