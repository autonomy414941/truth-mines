/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.MarkedFrameChartPath
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.UniversalQuotientChartSections

/-! # Cartesian change of base preserves the marked universal line quotient

The comparison is proved on real source frame sections. The mark prevents
a spurious twist by a line bundle from the base.
-/
open TruthMines.Core.AlgebraicGeometry.VectorBundle.SymmetricChart (sectionRing sectionModule)
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry Opposite TopologicalSpace
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.ChangeBase
open Relative TruthMines.Core.Algebra.SymmetricGrading
universe u
variable {X Y : Scheme.{u}} (f : X ⟶ Y) (E : Y.Modules) (d : ℕ) (h : HasLocalFrames E d)
  [IsAffineHom (pullback.diagonal (terminal.from X))]
  [IsAffineHom (pullback.diagonal (terminal.from Y))]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Each affine overlapping pair preserves the quotient as a morphism,
not merely the isomorphism class of its target on a trivialization. -/
theorem polarizationOnPair_quotient (A : Pair f E d) :
    (Scheme.Modules.pullback (chartIn ((Scheme.Modules.pullback f).obj E) d (HasLocalFrames.pullback f h) A.framed)).map (pulledQuotient f E d h) ≫
      (polarizationOnPair f E d h 1 A).hom =
    (Scheme.Modules.pullback (chartIn ((Scheme.Modules.pullback f).obj E) d (HasLocalFrames.pullback f h) A.framed)).map
      (tautologicalQuotient ((Scheme.Modules.pullback f).obj E) d (HasLocalFrames.pullback f h)) := by
  let F := (Scheme.Modules.pullback f).obj E
  let hf := HasLocalFrames.pullback f h
  let π := projection F d hf
  let ρ := projection E d h
  let γ := map f E d h
  let j := chartIn F d hf A.framed
  let i := chartIn E d h A.target
  let a := A.chartMap
  let U := A.target.val.val
  let V := A.source.val
  let P := π ⁻¹ᵁ V
  let B := ρ ⁻¹ᵁ U
  let J := i ⁻¹ᵁ B
  let ty := twistOnChart E d h 1 A.target
  let tx := twistOnChart F d hf 1 A.framed
  let qy := tautologicalQuotient E d h
  let qx := tautologicalQuotient F d hf
  let fy := ProjTwist.mapPullback A.graded A.irrelevant 1
  have hγ : P ≤ γ ⁻¹ᵁ B := by
    intro x hx
    have he : ρ (γ x) = f (π x) := congrArg (fun z : projectivization F d hf ⟶ Y ↦ z x) (cartesian f E d h).w
    change ρ (γ x) ∈ U
    rw [he]
    exact A.property hx
  have hj : ⊤ ≤ j ⁻¹ᵁ P := by
    intro x _
    change j x ∈ P
    rw [show P = j.opensRange from (chartRange F d hf A.framed).symm]
    exact ⟨x,rfl⟩
  have ha : ⊤ ≤ a ⁻¹ᵁ J := by
    intro x _
    change i (a x) ∈ B
    have he : γ (j x) = i (a x) :=
      congrArg (fun z : _ ⟶ projectivization E d h ↦ z x) (map_on_chart f E d h A)
    rw [← he]
    exact hγ (hj (Opens.mem_top x))
  have : IsIso fy := isIso_mapPullback_fromSymmetric (sectionRing E d A.target) (sectionModule E d A.target)
    A.graded A.irrelevant 1
  let pY (v : sectionModule E d A.target) := ProjTwist.polynomialSection _ 1 (op J) (degreeOne E d A.target v)
  let pX (W : (Proj (gradedPiece (sectionRing F d A.framed) (sectionModule F d A.framed))).Opens)
      (v : sectionModule E d A.target) := ProjTwist.polynomialSection _ 1 (op W)
    (degreeOne F d A.framed (pullSections f U V A.property v))
  have H := ChartPath.markedChart f π γ ρ (cartesian f E d h).w.symm j a i (map_on_chart f E d h A)
    E qy qx ty tx (asIso fy) A.target.property.choose_spec.2.some A.target.property.choose_spec.1
    V A.property hj hγ ha pY pX
    (fun v ↦ twistOnChart_quotient_restricted E d h A.target v J le_rfl)
    (fun W v ↦ twistOnChart_quotient_restricted F d hf A.framed (pullSections f U V A.property v) W (le_top.trans hj))
    (fun W v ↦ polarization_generator_restricted f E d A J W (le_top.trans ha) v)
  simpa only [pulledQuotient,polarizationOnPair,Iso.trans_hom,Iso.symm_hom,Iso.app_hom,Functor.mapIso_hom,
    asIso_hom,Category.assoc,ChartPath.pathIso] using H

/-- The genuine base-change comparison for the universal
line object, characterized by its common epimorphism. -/
def positiveTwistIso : (Scheme.Modules.pullback (map f E d h)).obj (twist E d h 1) ≅
    twist ((Scheme.Modules.pullback f).obj E) d (HasLocalFrames.pullback f h) 1 :=
  (existsTwistIsoOfQuotients f E d h (polarizationOnPair_quotient f E d h)).choose

theorem pulledQuotient_positiveTwistIso :
    pulledQuotient f E d h ≫ (positiveTwistIso f E d h).hom =
      tautologicalQuotient ((Scheme.Modules.pullback f).obj E) d (HasLocalFrames.pullback f h) :=
  (existsTwistIsoOfQuotients f E d h (polarizationOnPair_quotient f E d h)).choose_spec

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.ChangeBase
