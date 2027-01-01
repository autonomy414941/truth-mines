/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.ExceptionalChartMaps
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.LocallyDirectedChartDescent
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveBundleChowFormula
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveTautologicalQuotient

/-! # The positive relative Rees twist is the exceptional divisor ideal -/
public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open TruthMines.Core.AlgebraicGeometry.EtaleMotives TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
namespace TruthMines.Core.AlgebraicGeometry.Blowup
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X : Scheme.{u}} (I : X.IdealSheafData)
private abbrev idealCone : Cone (reesTwistDiagram I 1) := ⟨_,exceptionalIdealChartMaps I⟩
private theorem chartRange (U : X.affineOpens) :
    (reesChartIn I U).opensRange = projection I ⁻¹ᵁ U.val :=
  ((relativeReesData I).toBase_preimage_eq_opensRange_ι U).symm.trans
    (congrArg (fun A : X.Opens ↦ projection I ⁻¹ᵁ A) (Scheme.Opens.opensRange_ι U.val))

private theorem rangesDirected (U V : X.affineOpens)
    (x : ((reesChartIn I U).opensRange ⊓ (reesChartIn I V).opensRange : (scheme I).Opens)) :
    ∃ A : X.affineOpens, A ≤ U ∧ A ≤ V ∧ x.val ∈ (reesChartIn I A).opensRange := by
  have hu := (chartRange I U).le x.prop.1
  have hv := (chartRange I V).le x.prop.2
  obtain ⟨A,hA,hx,hle⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (show (projection I) x.val ∈ U.val ⊓ V.val from ⟨hu,hv⟩)
  exact ⟨⟨A,hA⟩,hle.trans inf_le_left,hle.trans inf_le_right,
    (chartRange I ⟨A,hA⟩).ge hx⟩

private theorem directImage_supported {Y T : Scheme.{u}} (j : T ⟶ Y) [IsOpenImmersion j]
    (M : T.Modules) (W : Y.Opens) : Function.Injective
    (fun x : Γ((Scheme.Modules.pushforward j).obj M,W) ↦
      ((Scheme.Modules.pushforward j).obj M).presheaf.map
        (homOfLE (show W ⊓ j.opensRange ≤ W from inf_le_left)).op x) := by
  have eq : j ⁻¹ᵁ (W ⊓ j.opensRange) = j ⁻¹ᵁ W := by
    ext x
    exact ⟨And.left,fun h ↦ ⟨h,⟨x,rfl⟩⟩⟩
  have ep : (Opens.map j.base).map (homOfLE (show W ⊓ j.opensRange ≤ W from inf_le_left)) = eqToHom eq :=
    Subsingleton.elim _ _
  rw [Scheme.Modules.pushforward_obj_presheaf_map,ep,eqToHom_op,eqToHom_map]
  exact (ConcreteCategory.bijective_of_isIso _).injective

private theorem idealLift_isIso : IsIso (limit.lift (reesTwistDiagram I 1) (idealCone I)) := by
  let D := reesTwistDiagram I 1
  let c := idealCone I
  let O (U : X.affineOpens) := (reesChartIn I U).opensRange
  have mo : Monotone O := by
    intro U V h; change (reesChartIn I U).opensRange ≤ (reesChartIn I V).opensRange
    rw [chartRange,chartRange]; exact fun _ hx ↦ h hx
  exact ChartDescent.isIso_locallyDirected_lift D c O mo
    (rangesDirected I) (relativeReesData I).cover.iSup_opensRange.ge (fun U W hw ↦ by
      change Function.Bijective (((exceptionalIdealChartMaps I).app (op U)).app W)
      rw [exceptionalIdealChartMaps_app]; exact exceptionalIdealChartComponent_bijective I U W hw)
    (fun U W ↦ directImage_supported (reesChartIn I U) (ProjTwist.moduleSheaf (reesPiece (I.ideal U)) 1) W)

/-- Stacks, Lemma 31.33.4(3): on the blowup of an arbitrary scheme in a
quasi-coherent ideal the positive relative Rees twist is canonically the ideal
of the exceptional divisor. Equivalently its dual is the divisor line
`O(E)`. Neither affine intersections, finiteness nor reducedness is assumed. -/
def exceptionalIdealLineIso : reesTwist I 1 ≅ ambientIdealModule (divisorInBlowup I).ker :=
  (@asIso _ _ _ _ (limit.lift (reesTwistDiagram I 1) (idealCone I)) (idealLift_isIso I)).symm

/-- Projection from the inverse comparison to a chart is exactly its canonical
adjoint restriction, before applying the local inclusion into the structure sheaf. -/
theorem exceptionalIdealLineIso_inv_π (U : X.affineOpens) :
    (exceptionalIdealLineIso I).inv ≫ limit.π (reesTwistDiagram I 1) (op U) = exceptionalIdealChartComponent I U := by
  change limit.lift (reesTwistDiagram I 1) (idealCone I) ≫ limit.π (reesTwistDiagram I 1) (op U) = _
  exact (limit.lift_π (idealCone I) (op U)).trans (exceptionalIdealChartMaps_app I U)

/-- Characterization over the structure sheaf: the chart projection of the
inverse comparison, followed by the homogeneous ideal inclusion, is the
ordinary restriction of the regular function defining the global ideal section. -/
theorem exceptionalIdealLineIso_chart (U : X.affineOpens) :
    (exceptionalIdealLineIso I).inv ≫ limit.π (reesTwistDiagram I 1) (op U) ≫
      (Scheme.Modules.pushforward (reesChartIn I U)).map (positiveTwistToStructure (I.ideal U)) =
        kernel.ι (SheafOfModules.unitToPushforwardObjUnit (divisorInBlowup I).ker.subschemeι.toRingCatSheafHom) ≫
          idealRestriction (reesChartIn I U) := by
  rw [←Category.assoc,exceptionalIdealLineIso_inv_π,exceptionalIdealChartComponent_inc]

/-- The exceptional scheme was defined as the scheme-theoretic inverse image
of the centre. Thus its kernel ideal is exactly the inverse-image ideal used
by the effective Cartier theorem. -/
theorem divisorInBlowup_ker : (divisorInBlowup I).ker = I.comap (projection I) := rfl

/-- Recovery of the genuine positive affine Rees twist from the global twist. -/
@[expose] def reesTwistOneOnAffine (U : X.affineOpens) :
    (Scheme.Modules.pullback (reesChartIn I U)).obj (reesTwist I 1) ≅
      ProjTwist.moduleSheaf (reesPiece (I.ideal U)) 1 :=
  (Scheme.Modules.pullback (reesChartIn I U)).mapIso (exceptionalIdealLineIso I) ≪≫ exceptionalIdealOnAffine I U

/-- The divisor ideal has actual open frames, even when the centre is not
finitely generated: on each affine base the degree-one Rees charts cover. -/
theorem exceptionalIdeal_isLine : IsRankOneSchemeModule (ambientIdealModule (divisorInBlowup I).ker) := by
  intro x
  let U := (relativeReesData I).cover.idx x
  obtain ⟨y,hy⟩ := (relativeReesData I).cover.covers x
  let J := I.ideal U
  have hJ : IsRankOneSchemeModule (ProjTwist.moduleSheaf (reesPiece J) 1) :=
    ProjTwist.isLine (reesPiece J) (fun a : J ↦ ⟨parameter J a,parameter_mem J a⟩) (affineCharts_cover J) 1
  obtain ⟨V,hV,⟨b⟩⟩ := isRankOneSchemeModule_iso (exceptionalIdealOnAffine I U).symm hJ y
  let j := reesChartIn I U
  exact ⟨j ''ᵁ V,⟨y,hV,hy⟩,⟨ProjectiveSpace.openImmersionImageFrame _ j V b⟩⟩

/-- Thus the intrinsic, independently descended positive twist is an invertible
module, with the sign fixed by the chart computation above. -/
theorem reesTwistOne_isLine : IsRankOneSchemeModule (reesTwist I 1) :=
  isRankOneSchemeModule_iso (exceptionalIdealLineIso I).symm (exceptionalIdeal_isLine I)

end TruthMines.Core.AlgebraicGeometry.Blowup
