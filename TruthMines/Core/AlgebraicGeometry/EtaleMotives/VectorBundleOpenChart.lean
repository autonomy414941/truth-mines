/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorBundleCompactification
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorTotalSpace
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.PolynomialProjectiveBaseChange
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FlatPullBaseChange

/-! # Realizing the total space as the open scalar chart

The complement embedding commutes with every change of affine open. Its
formula uses the module sections themselves, not chosen transition matrices. -/
open TruthMines.Core.AlgebraicGeometry.VectorBundle.SymmetricChart (sectionRing sectionModule res chartGraded chart_scalar chart_generator)
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry Opposite SymmetricAlgebra HomogeneousLocalization
open TruthMines.Core.Algebra.SymmetricGrading
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorTotalSpace
universe u
variable {X : Scheme.{u}} (E : X.Modules) (d : ℕ) (he : HasLocalFrames E d)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts
open Relative
abbrev affineIn (U : FramedAffine E d) := (gluing E d he).cover.f U

/-- The actual affine spectrum is the standard open at the last generator. -/
def openOn (U : FramedAffine E d) :
    affineModel (sectionRing E d U) (sectionModule E d U) ⟶
      affineProjectivization Γ(X,U.val.val) Γ(augmented E,U.val.val) :=
  (Scheme.Spec.mapIso (scalarChartEquiv (augmentedSections E U.val.val)).toCommRingCatIso.op).hom ≫
    Proj.awayι _ _ (scalarCoordinate_mem (augmentedSections E U.val.val)) zero_lt_one

instance (U : FramedAffine E d) : IsOpenImmersion (openOn E d U) := by
  delta openOn; infer_instance

theorem openOn_range (U : FramedAffine E d) : (openOn E d U).opensRange =
    Proj.basicOpen (gradedPiece Γ(X,U.val.val) Γ(augmented E,U.val.val)) (scalarCoordinate (augmentedSections E U.val.val)) := by
  exact (Scheme.Hom.opensRange_comp_of_isIso (Scheme.Spec.mapIso (scalarChartEquiv (augmentedSections E U.val.val)).toCommRingCatIso.op).hom _).trans (Proj.opensRange_awayι _ _ _ _)

theorem openOn_projection (U : FramedAffine E d) :
    openOn E d U ≫ Projectivization.affineProjection = VectorTotalSpace.affineProjection := by
  let e := augmentedSections E U.val.val
  let t := scalarCoordinate e
  rw [openOn,Projectivization.affineProjection,Category.assoc,Proj.awayι_toSpecZero_assoc]
  change Spec.map (CommRingCat.ofHom (scalarChartEquiv e).toRingHom) ≫ _ = _
  simp only [←Spec.map_comp,←CommRingCat.ofHom_comp]
  change Spec.map (CommRingCat.ofHom _) = Spec.map (CommRingCat.ofHom (algebraMap Γ(X,U.val.val) (SymmetricAlgebra Γ(X,U.val.val) Γ(E,U.val.val))))
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change scalarChartMap e (fromZeroRingHom _ _ (Projectivization.scalarZero a)) = _
  have hp : algebraMap Γ(X,U.val.val) (SymmetricAlgebra Γ(X,U.val.val) Γ(augmented E,U.val.val)) a ∈
      gradedPiece Γ(X,U.val.val) Γ(augmented E,U.val.val) (0 • (1:ℕ)) := by simp [gradedPiece]
  have H : fromZeroRingHom _ (Submonoid.powers t) (Projectivization.scalarZero a) =
      Away.mk _ (scalarCoordinate_mem e) 0 _ hp := by
    apply HomogeneousLocalization.val_injective
    apply congrArg (fun q : Submonoid.powers t ↦ Localization.mk (algebraMap _ _ a) q)
    exact Subtype.ext (pow_zero _).symm
  rw [H,scalarChartMap_mk,AlgHom.commutes]
  rfl

private theorem restrict_coordinate {U V : FramedAffine E d} (h : U ≤ V) :
    chartGraded (augmented E) _ (U := augmentOpen E d U) (V := augmentOpen E d V) h
      (scalarCoordinate (augmentedSections E V.val.val)) = scalarCoordinate (augmentedSections E U.val.val) := by
  rw [scalarCoordinate,chart_generator,scalarCoordinate]
  apply congrArg (ι _ _)
  let H := (homOfLE (show U.val.val ≤ V.val.val from h)).op
  have hz := PresheafOfModules.naturality_apply (biprod.inr : SheafOfModules.unit X.ringCatSheaf ⟶ augmented E).val H (1 : Γ(X,V.val.val))
  change res (augmented E) _ (U := augmentOpen E d U) (V := augmentOpen E d V) h
    ((biprod.inl : E ⟶ augmented E).val.app _ 0 + (biprod.inr : _ ⟶ augmented E).val.app _ (1 : Γ(X,V.val.val))) =
    (biprod.inl : E ⟶ augmented E).val.app _ 0 + (biprod.inr : _ ⟶ augmented E).val.app _ (1 : Γ(X,U.val.val))
  rw [show (biprod.inl : E ⟶ augmented E).val.app (op V.val.val) 0 = 0 from
    ((biprod.inl : E ⟶ augmented E).val.app (op V.val.val)).hom.map_zero,zero_add,
    show (biprod.inl : E ⟶ augmented E).val.app (op U.val.val) 0 = 0 from
    ((biprod.inl : E ⟶ augmented E).val.app (op U.val.val)).hom.map_zero,zero_add]
  exact hz.symm.trans (congrArg (fun z : Γ(X,U.val.val) ↦ (biprod.inr : SheafOfModules.unit X.ringCatSheaf ⟶ augmented E).val.app (op U.val.val) z)
    (show X.presheaf.map H (1 : Γ(X,V.val.val)) = 1 from map_one _))

private theorem evaluation_restrict {U V : FramedAffine E d} (h : U ≤ V)
    (a : SymmetricAlgebra _ (sectionModule (augmented E) _ (augmentOpen E d V))) :
    scalarEvaluation (augmentedSections E U.val.val)
      (chartGraded (augmented E) _ (U := augmentOpen E d U) (V := augmentOpen E d V) h a) =
    chartGraded E d h (scalarEvaluation (augmentedSections E V.val.val) a) := by
  induction a using SymmetricAlgebra.induction with
  | algebraMap a => rw [chart_scalar,AlgHom.commutes,AlgHom.commutes,chart_scalar]
  | ι w =>
    rw [chart_generator,scalarEvaluation_generator,scalarEvaluation_generator,map_add,chart_generator,chart_scalar]
    congr 1
    · apply congrArg (ι _ _)
      exact PresheafOfModules.naturality_apply (biprod.fst : augmented E ⟶ E).val
        (homOfLE (show U.val.val ≤ V.val.val from h)).op w
    · apply congrArg (algebraMap _ _)
      exact PresheafOfModules.naturality_apply (biprod.snd : augmented E ⟶ SheafOfModules.unit X.ringCatSheaf).val
        (homOfLE (show U.val.val ≤ V.val.val from h)).op w
  | mul _ _ ha hb => simp only [map_mul,ha,hb]
  | add _ _ ha hb => simp only [map_add,ha,hb]

set_option maxHeartbeats 700000 in
theorem openOn_compatible {U V : FramedAffine E d} (h : U ≤ V) :
    openOn E d U ≫ (Relative.chartFunctor (augmented E) _ (augmented_hasLocalFrames E d he)).map
      (homOfLE (show augmentOpen E d U ≤ augmentOpen E d V from h)) =
    (chartFunctor E d he).map (homOfLE h) ≫ openOn E d V := by
  let F := chartGraded (augmented E) (d+1) (U := augmentOpen E d U) (V := augmentOpen E d V) h
  let eU := augmentedSections E U.val.val
  let eV := augmentedSections E V.val.val
  change (Spec.map (CommRingCat.ofHom (scalarChartMap eU)) ≫ Proj.awayι _ _ _ _) ≫ Proj.map F _ = Spec.map (CommRingCat.ofHom (chartGraded E d h).toRingHom) ≫ Spec.map (CommRingCat.ofHom (scalarChartMap eV)) ≫ Proj.awayι _ _ _ _
  rw [Category.assoc]
  apply ProjectiveSpace.square_on_away F _ (scalarCoordinate_mem eV) (scalarCoordinate_mem eU) zero_lt_one (restrict_coordinate E d h)
  intro n x hx
  change scalarChartMap _ (Away.mk _ _ _ _ _) = chartGraded E d h (scalarChartMap _ (Away.mk _ _ _ _ _))
  rw [scalarChartMap_mk,scalarChartMap_mk,evaluation_restrict]

def affineChartToCompletion (U : FramedAffine E d) : affineModel (sectionRing E d U) (sectionModule E d U) ⟶ completion E d he := openOn E d U ≫ completionChart E d he U

theorem affineChartToCompletion_compatible {U V : FramedAffine E d} (h : U ≤ V) :
    (chartFunctor E d he).map (homOfLE h) ≫ affineChartToCompletion E d he V = affineChartToCompletion E d he U := by
  rw [affineChartToCompletion,←Category.assoc,←openOn_compatible,Category.assoc]
  exact congrArg (fun f ↦ openOn E d U ≫ f)
    (chartOver (augmented E) _ (augmented_hasLocalFrames E d he) (show augmentOpen E d U ≤ augmentOpen E d V from h))

def affineEmbedding : total E d he ⟶ completion E d he :=
  (gluing E d he).cover.glueMorphismsOfLocallyDirected (affineChartToCompletion E d he)
    (fun h ↦ affineChartToCompletion_compatible E d he (leOfHom h))

@[reassoc] theorem chart_affineEmbedding (U : FramedAffine E d) :
    affineIn E d he U ≫ affineEmbedding E d he = affineChartToCompletion E d he U :=
  (gluing E d he).cover.map_glueMorphismsOfLocallyDirected (affineChartToCompletion E d he)
    (fun h ↦ affineChartToCompletion_compatible E d he (leOfHom h)) U

theorem affineEmbedding_over : affineEmbedding E d he ≫ completionProjection E d he = projection E d he := by
  apply (gluing E d he).cover.hom_ext
  intro U
  rw [←Category.assoc,chart_affineEmbedding]
  change (openOn E d U ≫ completionChart E d he U) ≫ _ = affineIn E d he U ≫ _
  rw [Category.assoc,←(Relative.affineChart_isPullback _ _ _ (augmentOpen E d U)).w,
    ←(affineChart_isPullback E d he U).w]
  change openOn E d U ≫ (Projectivization.affineProjection ≫ _) ≫ _ = _
  rw [←Category.assoc,←Category.assoc,openOn_projection]

theorem affineEmbedding_cartesian (U : FramedAffine E d) :
    IsPullback (openOn E d U) (affineIn E d he U) (completionChart E d he U) (affineEmbedding E d he) := by
  apply IsOpenImmersion.isPullback _ _ _ _ (chart_affineEmbedding E d he U)
  change affineEmbedding E d he ⁻¹ᵁ (chartIn _ _ _ (augmentOpen E d U)).opensRange = _
  rw [chartRange,←Scheme.Hom.comp_preimage,affineEmbedding_over]
  exact (((gluing E d he).toBase_preimage_eq_opensRange_ι U).symm.trans
    (congrArg (fun O : X.Opens ↦ projection E d he ⁻¹ᵁ O) (Scheme.Opens.opensRange_ι U.val.val))).symm

instance : IsOpenImmersion (affineEmbedding E d he) := by
  apply onCompletionCharts E d he _ @IsOpenImmersion
  intro U
  rw [←(affineEmbedding_cartesian E d he U).flip.isoPullback_inv_snd]
  infer_instance

/-- Scheme-theoretic infinity and the actual affine total space are complements. -/
theorem infinity_complement :
    Set.range (infinity E d he) = (Set.range (affineEmbedding E d he))ᶜ := by
  ext x
  obtain ⟨_,⟨U,rfl⟩,hx,_⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp
    (isBasis_framedAffines E d he) (TopologicalSpace.Opens.mem_top (completionProjection E d he x))
  have hx' : x ∈ (completionChart E d he U).opensRange := by
    change x ∈ (chartIn _ _ _ (augmentOpen E d U)).opensRange
    rw [chartRange]; exact hx
  obtain ⟨z,rfl⟩ := hx'
  change z ∈ completionChart E d he U ⁻¹' Set.range (infinity E d he) ↔
    z ∉ completionChart E d he U ⁻¹' Set.range (affineEmbedding E d he)
  have hi := Set.ext_iff.mp (range_of_pullback_square (infinityChart_cartesian E d he U)) z
  have hj := Set.ext_iff.mp (range_of_pullback_square (affineEmbedding_cartesian E d he U)) z
  apply hi.symm.trans
  apply Iff.trans _ (not_congr hj)
  have h : (Set.range (cutOn E d U))ᶜ = Set.range (openOn E d U) := by
    exact (cutOn_complement E d U).trans (congrArg (fun O : (affineProjectivization Γ(X,U.val.val) Γ(augmented E,U.val.val)).Opens ↦ O.carrier) (openOn_range E d U)).symm
  classical
  simp only [←h,Set.mem_compl_iff,not_not]

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorTotalSpace
