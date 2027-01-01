/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre.RegularChartRestriction
/-! # Framed-chart naturality of the completed normal grading
The restriction fixes the compactifying variable and uses both native
projections of the augmented conormal sheaf. No frame transition is presumed
to be the identity; the unaugmented geometric chart square provides it. -/
open TruthMines.Core.AlgebraicGeometry.AffineOpenRestriction (affineRestriction)
open TruthMines.Core.AlgebraicGeometry.VectorBundle.SymmetricChart (scalarRes res chartGraded chart_scalar chart_generator)
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Polynomial SymmetricAlgebra
open TruthMines.Core.AlgebraicGeometry.EtaleMotives TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
open Projectivization Projectivization.Relative
namespace TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre
universe u
variable {X : Scheme.{u}} (I : X.IdealSheafData) (c : ℕ) (h : LocallyRegularSequence I c)
  {U V : X.affineOpens} (a : U ≤ V)
  (b : OpenVectorFrame (conormalModule I) (centerOpen I U) c)
  (d : OpenVectorFrame (conormalModule I) (centerOpen I V) c)
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "E" => conormalModule I
local notation "A" => VectorTotalSpace.augmented E
local notation "i" => centerFramed_le I c a b d
local notation "qU" => comparisonRing I c h U b
local notation "qV" => comparisonRing I c h V d
local notation "F" => chartGraded E c i
local notation "G" => chartGraded A (c+1)
  (U := VectorTotalSpace.augmentOpen E c (frameU I c U b))
  (V := VectorTotalSpace.augmentOpen E c (frameU I c V d)) i
local notation "φ" => normalMap (affineRestriction a).hom (I.ideal V) (I.ideal U) (I.map_ideal a).le
attribute [local instance] completionRing
private theorem coeff_restrict (v : algSource I V) : φ (qV v) = qU (F v) :=
  DFunLike.congr_fun (regularChart_restrict I c h a b d) v

private theorem map_linear_form {P Q : Type u} [CommRing P] [CommRing Q] (f : P →+* Q) (x y : P) :
    (Polynomial.C x + Polynomial.C y * Polynomial.X).map f =
      Polynomial.C (f x) + Polynomial.C (f y) * Polynomial.X := by
  rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_C,Polynomial.map_X]

set_option maxHeartbeats 650000 in
/-- The actual graded square, not merely isomorphic chart objects. -/
theorem completedRegular_restrict :
    (completionCoeffGraded (affineRestriction a).hom (I.ideal V) (I.ideal U) (I.map_ideal a)).comp
        (completedRegularGraded I c h V d) =
      (completedRegularGraded I c h U b).comp G := by
  apply DFunLike.ext
  intro z
  change ((completedRegularGraded I c h V d) z).map φ = completedRegularGraded I c h U b (G z)
  induction z using SymmetricAlgebra.induction with
  | algebraMap r =>
    rw [completedRegular_scalar,Polynomial.map_C,chart_scalar,completedRegular_scalar,
      coeff_restrict,chart_scalar]
  | ι w =>
    let eV := VectorTotalSpace.augmentedSections E (centerOpen I V)
    let eU := VectorTotalSpace.augmentedSections E (centerOpen I U)
    let iA : VectorTotalSpace.augmentOpen E c (frameU I c U b) ≤
        VectorTotalSpace.augmentOpen E c (frameU I c V d) := i
    let v := res A (c+1) iA w
    let H := (homOfLE (show centerOpen I U ≤ centerOpen I V from i)).op
    have h₁ : res E c i (eV w).1 = (eU v).1 :=
      (PresheafOfModules.naturality_apply (biprod.fst : A ⟶ E).val H w).symm
    have h₂ : scalarRes E c i (eV w).2 = (eU v).2 :=
      (PresheafOfModules.naturality_apply
        (biprod.snd : A ⟶ SheafOfModules.unit I.subscheme.ringCatSheaf).val H w).symm
    have a₁ := coeff_restrict I c h a b d (ι _ _ (eV w).1)
    have a₂ := coeff_restrict I c h a b d (algebraMap _ (algSource I V) (eV w).2)
    rw [chart_generator E c i,h₁] at a₁
    rw [chart_scalar E c i,h₂] at a₂
    rw [chart_generator A (c+1) iA,completedRegular_generator I c h V d w]
    have mp := @map_linear_form (normalRing (I.ideal V)) (normalRing (I.ideal U))
      (Ideal.Quotient.commRing _) (Ideal.Quotient.commRing _) φ
      (qV (ι _ _ (eV w).1)) (qV (algebraMap _ (algSource I V) (eV w).2))
    refine mp.trans ?_
    rw [completedRegular_generator I c h U b v,a₁,a₂]
  | mul _ _ hx hy => simp only [map_mul,Polynomial.map_mul,hx,hy]
  | add _ _ hx hy => simp only [map_add,Polynomial.map_add,hx,hy]
end TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre
end
