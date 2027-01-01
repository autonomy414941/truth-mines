/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.PolarizedQuotientCharts
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ComposedModuleSectionPullback

/-! # Sections of a universal quotient in its actual projective chart -/
open TruthMines.Core.AlgebraicGeometry.VectorBundle.SymmetricChart (sectionRing sectionModule)
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry Opposite
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.Relative
open TruthMines.Core.Algebra.SymmetricGrading
universe u
variable {X : Scheme.{u}} (E : X.Modules) (d : ℕ) (h : HasLocalFrames E d)
  [IsAffineHom (pullback.diagonal (terminal.from X))]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem adjoint_on_section {Y Z : Scheme.{u}} (j : Y ⟶ Z) (M : Z.Modules) (N : Y.Modules)
    (q : M ⟶ (Scheme.Modules.pushforward j).obj N) (U : Z.Opens) (v : Γ(M,U)) :
    (((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _).symm q).app (j ⁻¹ᵁ U)
      (pullModuleSection j M U v) = q.app U v := by
  let ad := Scheme.Modules.pullbackPushforwardAdjunction j
  have hm : ad.unit.app _ ≫ (Scheme.Modules.pushforward j).map ((ad.homEquiv _ _).symm q) = q :=
    (ad.homEquiv_unit _ _ _).symm.trans ((ad.homEquiv _ _).apply_symm_apply _)
  exact congrArg (fun t : M ⟶ (Scheme.Modules.pushforward j).obj N ↦ t.app U v) hm

/-- The chart isomorphism on a pulled global section is precisely the
component of the defining limit. -/
theorem twistOnChart_section (n : ℕ) (A : FramedAffine E d) (W : (projectivization E d h).Opens)
    (v : Γ(twist E d h n,W)) :
    ((twistOnChart E d h n A).hom.app ((chartIn E d h A) ⁻¹ᵁ W))
      (pullModuleSection (chartIn E d h A) (twist E d h n) W v) =
    (limit.π (twistDiagram E d h n) (op A)).app W v := by
  let j := chartIn E d h A
  let M := twist E d h n
  let N := ProjTwist.moduleSheaf (gradedPiece (sectionRing E d A) (sectionModule E d A)) n
  let q := limit.π (twistDiagram E d h n) (op A)
  exact (adjoint_on_section j M N (q ≫ 𝟙 _) W v).trans
    (congrArg (fun t : M ⟶ (Scheme.Modules.pushforward j).obj N ↦ t.app W v) (Category.comp_id q))

/-- The global quotient, pulled onto an actual chart and tested on a
generator on the base open, is the expected homogeneous polynomial. -/
theorem twistOnChart_quotient_section (A : FramedAffine E d) (v : sectionModule E d A) :
    let W := vertical E d h A
    let j := chartIn E d h A
    let π := projection E d h
    let b := pullModuleSection π E A.val.val v
    (((Scheme.Modules.pullback j).map (tautologicalQuotient E d h) ≫ (twistOnChart E d h 1 A).hom).app (j ⁻¹ᵁ W))
      (pullModuleSection j ((Scheme.Modules.pullback π).obj E) W b) =
    rawSection E d h A W v := by
  dsimp only
  rw [Scheme.Modules.Hom.comp_app,ConcreteCategory.comp_apply,←pullModuleSection_natural,twistOnChart_section]
  rw [tautologicalQuotient_section]
  exact basisComponent_eval E d h A v

/-- Restricting the chart computation to a smaller open gives exactly
the homogeneous section there. -/
theorem twistOnChart_quotient_restricted (A : FramedAffine E d) (v : sectionModule E d A)
    (S : (Proj (gradedPiece (sectionRing E d A) (sectionModule E d A))).Opens) (hs : S ≤ (chartIn E d h A) ⁻¹ᵁ vertical E d h A) :
    let W := vertical E d h A
    let j := chartIn E d h A
    let π := projection E d h
    let b := pullModuleSection π E A.val.val v
    (((Scheme.Modules.pullback j).map (tautologicalQuotient E d h) ≫ (twistOnChart E d h 1 A).hom).app S)
      (pullSections j W S hs b) =
    ProjTwist.polynomialSection _ 1 (op S) (degreeOne E d A v) := by
  let j := chartIn E d h A
  let p := (Scheme.Modules.pullback j).map (tautologicalQuotient E d h) ≫ (twistOnChart E d h 1 A).hom
  let W := vertical E d h A
  let b := pullModuleSection (projection E d h) E A.val.val v
  change p.app S (((Scheme.Modules.pullback j).obj _).presheaf.map _ (pullModuleSection j _ W b)) = _
  rw [hom_on_restricted_section]
  have hp := twistOnChart_quotient_section E d h A v
  change p.app (j ⁻¹ᵁ W) (pullModuleSection j _ W b) = _ at hp
  rw [hp]
  rfl

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.Relative

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.ChangeBase
open Relative TruthMines.Core.Algebra.SymmetricGrading
universe u
variable {X Y : Scheme.{u}} (f : X ⟶ Y) (E : Y.Modules) (d : ℕ)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The true graded comparison sends a degree-one section to the section
of its transported vector on every subopen. -/
theorem polarization_generator_restricted (A : Pair f E d)
    (U : (Proj (gradedPiece (sectionRing E d A.target) (sectionModule E d A.target))).Opens)
    (W : (Proj (gradedPiece (sectionRing ((Scheme.Modules.pullback f).obj E) d A.framed) (sectionModule ((Scheme.Modules.pullback f).obj E) d A.framed))).Opens)
    (w : W ≤ A.chartMap ⁻¹ᵁ U) (v : sectionModule E d A.target) :
    (ProjTwist.mapPullback A.graded A.irrelevant 1).app W
      (pullSections A.chartMap U W w
        (ProjTwist.polynomialSection _ 1 (op U) (degreeOne E d A.target v))) =
    ProjTwist.polynomialSection _ 1 (op W) (degreeOne ((Scheme.Modules.pullback f).obj E) d A.framed
        (pullSections f A.target.val.val A.source.val A.property v)) := by
  change (ProjTwist.mapPullback A.graded A.irrelevant 1).app W
    (((Scheme.Modules.pullback A.chartMap).obj _).presheaf.map _ (pullModuleSection A.chartMap _ U _)) = _
  let m := ProjTwist.polynomialSection _ 1 (op U) (degreeOne E d A.target v)
  let e := ProjTwist.mapPullback A.graded A.irrelevant 1
  exact (hom_on_restricted_section e w (pullModuleSection A.chartMap _ U m)).trans
    (congrArg (fun y ↦ (ProjTwist.moduleSheaf (gradedPiece (sectionRing ((Scheme.Modules.pullback f).obj E) d A.framed)
      (sectionModule ((Scheme.Modules.pullback f).obj E) d A.framed)) 1).presheaf.map (homOfLE w).op y)
      (polarization_generator f E d A U v))

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.ChangeBase
