/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre.RegularTargetMark
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.PolynomialProjectiveBaseChange

/-! # The finite chart of the regular normal-cone completion

Evaluation at the marked scalar coordinate S=1 recovers the canonical
normal-cone isomorphism on every framed chart, including its map on
the degree-one sections, not merely the underlying open subset. -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits SymmetricAlgebra
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation Projectivization
open TruthMines.Core.Algebra.SymmetricGrading
open TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
namespace TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre
universe u
variable {X : Scheme.{u}} (I : X.IdealSheafData) (c : ℕ) (h : LocallyRegularSequence I c)
  (U : FramedAmbient I c)
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "E" => conormalModule I
local notation "K" => I.ideal U.val
local notation "A" => Γ(I.subscheme,centerOpen I U.val)
local notation "V" => Γ(VectorTotalSpace.augmented E,centerOpen I U.val)
local notation "b" => U.property.some
local notation "q" => comparisonRing I c h U.val b
local notation "G" => completedRegularGraded I c h U.val b
local notation "eps" => VectorTotalSpace.augmentedSections E (centerOpen I U.val)
attribute [local instance] completionRing

set_option maxHeartbeats 720000 in
/-- Evaluating the actual graded comparison at S=1 agrees with pulling
the vector part across the affine normal-bundle comparison. -/
theorem eval_regularCompletion (x : SymmetricAlgebra A V) :
    (G x).eval 1 = q (VectorTotalSpace.scalarEvaluation eps x) := by
  induction x using SymmetricAlgebra.induction with
  | algebraMap a => rw [completedRegular_scalar,Polynomial.eval_C,AlgHom.commutes]
  | ι v =>
    rw [completedRegular_generator,VectorTotalSpace.scalarEvaluation_generator,map_add]
    simp
  | add x y hx hy =>
    simp only [map_add,Polynomial.eval_add,hx,hy]
  | mul x y hx hy =>
    change Polynomial.evalRingHom (1 : normalRing K) (G (x*y)) = q (VectorTotalSpace.scalarEvaluation eps (x*y))
    simp only [map_mul]
    rw [show Polynomial.evalRingHom (1 : normalRing K) (G x) = _ from hx,
      show Polynomial.evalRingHom (1 : normalRing K) (G y) = _ from hy]

/-- The regular completed comparison restricts *as a morphism* to
the canonical Spec of the conormal symmetric algebra over each chart. -/
theorem regularFiniteChart :
    affineConeIntoCompletion K ≫ (regularCompletionChartIso I c h U).hom =
      Spec.map q ≫ VectorTotalSpace.openOn E c (frameU I c U.val b) := by
  rw [affineConeIntoCompletion_dehomogenize,Category.assoc]
  change Spec.map (CommRingCat.ofHom (affineDehomogenize K)) ≫ Proj.awayι _ _ _ _ ≫ Proj.map G _ =
    Spec.map q ≫ Spec.map (CommRingCat.ofHom (VectorTotalSpace.scalarChartMap eps)) ≫ Proj.awayι _ _ _ _
  apply ProjectiveSpace.square_on_away G _ (VectorTotalSpace.scalarCoordinate_mem eps)
    (completionVariable_mem_one K) zero_lt_one (regularTimePolynomial I c h U)
  intro n x hx
  rw [affineDehomogenize_mk,VectorTotalSpace.scalarChartMap_mk]
  exact eval_regularCompletion I c h U x

/-- The finite comparison is independent of all choices of frames. -/
@[reassoc] theorem regularConeInCompletion :
    coneInExceptional I ≫ (regularCompletedBundleIso I c h).hom =
      regularConeMap I c h ≫ VectorTotalSpace.affineEmbedding E c (he I c h) := by
  let S : (globalNormalCone I).OpenCover := {
    I₀ := FramedAmbient I c
    X u := Spec (CommRingCat.of (normalRing (I.ideal u.val)))
    f u := coneIn I u.val
    mem₀ := by
      rw [Scheme.presieve₀_mem_precoverage_iff]
      refine ⟨fun x ↦ ?_,fun v ↦ inferInstanceAs (IsOpenImmersion (coneIn I v.val))⟩
      obtain ⟨v,hv,fr,_⟩ := goodChart_at I c h (normalConeToCenter I x)
      refine ⟨⟨v,fr⟩,?_⟩
      change x ∈ (coneIn I v).opensRange
      rw [coneRange]; exact hv }
  apply S.hom_ext
  intro T
  change coneIn I T.val ≫ coneInExceptional I ≫ regularCompletedMap I c h =
    coneIn I T.val ≫ regularConeMap I c h ≫ _
  rw [←affineConeIntoCompletion_global_assoc,regularCompletedMap_chart]
  rw [←(coneMap_cartesian I c h T.val T.property.some).w_assoc]
  change affineConeIntoCompletion _ ≫ (regularCompletionChartIso I c h T).hom ≫ _ =
    Spec.map _ ≫ VectorTotalSpace.affineIn _ _ _ _ ≫ VectorTotalSpace.affineEmbedding _ _ _
  rw [VectorTotalSpace.chart_affineEmbedding]
  exact (Category.assoc ..).symm.trans (((regularFiniteChart I c h T) =≫ _).trans (Category.assoc ..))

end TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre
end
