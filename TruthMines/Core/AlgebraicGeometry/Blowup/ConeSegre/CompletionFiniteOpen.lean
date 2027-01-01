/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre.CompletedRefinedCone
public import TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre.ProjectiveQuotientComposition
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorAffineZeroSection

/-! # Base change preserves the finite open of a completed normal bundle

The pullback finite chart is obtained by its actual Cartesian square.
The description at infinity uses the quotient by the scalar line,
so no flatness or reducedness assumption is imposed on the test. -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TruthMines.Core.AlgebraicGeometry.EtaleMotives Projectivization
open Projectivization.Relative NormalDeformation
namespace TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
universe u
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts
  preservesBinaryBiproducts_of_preservesBinaryCoproducts
variable {X Y : Scheme.{u}} (f : Y ⟶ X) (E : X.Modules) (r : ℕ) (he : HasLocalFrames E r)
local notation "F" => (Scheme.Modules.pullback f).obj E
local notation "hf" => HasLocalFrames.pullback f he
local notation "A" => VectorTotalSpace.augmented E
local notation "B" => VectorTotalSpace.augmented F
local notation "hA" => VectorTotalSpace.augmented_hasLocalFrames E r he
local notation "hB" => VectorTotalSpace.augmented_hasLocalFrames F r hf
local notation "m" => completionBaseMap f E r he
local notation "s" => VectorTotalSpace.ChangeBase.baseChangeMap (f:=f) he
local notation "q" => VectorTotalSpace.projection E r he
local notation "qF" => VectorTotalSpace.projection F r hf
local notation "π" => VectorTotalSpace.completionProjection E r he
local notation "πF" => VectorTotalSpace.completionProjection F r hf
local notation "o" => VectorTotalSpace.affineEmbedding E r he
local notation "oF" => VectorTotalSpace.affineEmbedding F r hf
local notation "i" => VectorTotalSpace.infinity E r he
local notation "iF" => VectorTotalSpace.infinity F r hf

theorem augmentedPullIso_fst :
    (augmentedPullIso f E).hom ≫ (biprod.fst : B ⟶ F) =
      (Scheme.Modules.pullback f).map (biprod.fst : A ⟶ E) := by
  simp [augmentedPullIso]

/-- The missing hyperplane, not just its cohomology class, is natural. -/
@[reassoc] theorem completionBaseMap_infinity :
    iF ≫ m = ChangeBase.map f E r he ≫ i := by
  let G := Scheme.Modules.pullback f
  let α := augmentedPullIso f E
  let p := (biprod.fst : B ⟶ F)
  let hP := HasLocalFrames.pullback f hA
  let : Epi (G.map (biprod.fst : A ⟶ E)) := by
    have : G.IsLeftAdjoint := (Scheme.Modules.pullbackPushforwardAdjunction f).isLeftAdjoint
    infer_instance
  rw [VectorTotalSpace.infinity_eq_quotient,VectorTotalSpace.infinity_eq_quotient]
  change Projectivization.Quotient.map hB hf p ≫ Projectivization.Quotient.map hP hB α.hom ≫ ChangeBase.map f A (r+1) hA = _
  rw [←Category.assoc,projectiveQuotient_comp hP hB hf α.hom p]
  simpa only [show α.hom ≫ p = G.map (biprod.fst : A ⟶ E) from augmentedPullIso_fst f E] using
    (Quotient.changeBase_comm f hA he (biprod.fst : A ⟶ E))

theorem completionBaseMap_infinity_cartesian :
    IsPullback iF (ChangeBase.map f E r he) m i := by
  apply IsPullback.of_right _ (completionBaseMap_infinity f E r he) (completionBaseMap_cartesian f E r he).flip
  rw [VectorTotalSpace.infinity_over,VectorTotalSpace.infinity_over]
  exact (ChangeBase.cartesian f E r he).flip

/-- The actual chart over the test is the inverse image of the original
finite chart, obtained from the vector bundle base-change comparison. -/
def pulledFiniteOpen : VectorTotalSpace.total F r hf ⟶ VectorTotalSpace.completion F r hf :=
  (completionBaseMap_cartesian f E r he).lift (s ≫ o) qF (by
    rw [Category.assoc,VectorTotalSpace.affineEmbedding_over]
    exact (VectorTotalSpace.ChangeBase.isPullback (f:=f) he).w)

@[reassoc] theorem pulledFiniteOpen_old : pulledFiniteOpen f E r he ≫ m = s ≫ o :=
  (completionBaseMap_cartesian f E r he).lift_fst ..
@[reassoc] theorem pulledFiniteOpen_base : pulledFiniteOpen f E r he ≫ πF = qF :=
  (completionBaseMap_cartesian f E r he).lift_snd ..

theorem pulledFiniteOpen_cartesian : IsPullback s (pulledFiniteOpen f E r he) o m := by
  apply IsPullback.of_bot _ (pulledFiniteOpen_old f E r he).symm (completionBaseMap_cartesian f E r he)
  rw [pulledFiniteOpen_base,VectorTotalSpace.affineEmbedding_over]
  exact VectorTotalSpace.ChangeBase.isPullback (f:=f) he

instance : IsOpenImmersion (pulledFiniteOpen f E r he) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) (pulledFiniteOpen_cartesian f E r he) inferInstance

theorem pulledFiniteOpen_range : Set.range (pulledFiniteOpen f E r he) = Set.range oF := by
  have h₁ := range_of_pullback_square (pulledFiniteOpen_cartesian f E r he).flip
  have h₂ := range_of_pullback_square (completionBaseMap_infinity_cartesian f E r he)
  rw [VectorTotalSpace.infinity_complement,VectorTotalSpace.infinity_complement] at h₂
  rw [h₁]
  exact (compl_injective h₂).symm

/-- Two coordinatizations of the same genuine affine open, over the test center. -/
def finiteOpenReindex : VectorTotalSpace.total F r hf ≅ VectorTotalSpace.total F r hf :=
  IsOpenImmersion.isoOfRangeEq (pulledFiniteOpen f E r he) oF (pulledFiniteOpen_range f E r he)

@[reassoc] theorem finiteOpenReindex_embedding : (finiteOpenReindex f E r he).hom ≫ oF = pulledFiniteOpen f E r he :=
  IsOpenImmersion.isoOfRangeEq_hom_fac ..

@[reassoc] theorem finiteOpenReindex_base : (finiteOpenReindex f E r he).hom ≫ qF = qF := by
  rw [←VectorTotalSpace.affineEmbedding_over F r hf,←Category.assoc,finiteOpenReindex_embedding,
    pulledFiniteOpen_base,VectorTotalSpace.affineEmbedding_over]

end TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
end
