/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.TorusCharts

/-! # The global trivialization on the punctured time line

The two projections are part of the Cartesian statement: the isomorphism
does not merely identify abstract schemes chart by chart. -/

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
@[expose] public noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u
variable {X : Scheme.{u}} {k : Type u} [CommRing k] (s : X ⟶ Spec (CommRingCat.of k))
  (I : X.IdealSheafData)

theorem scalarRestriction_spec (U : X.affineOpens) :
    Spec.map (CommRingCat.ofHom (scalarRestriction s U)) = U.2.isoSpec.inv ≫ U.1.ι ≫ s := by
  have h := IsAffineOpen.SpecMap_appLE_fromSpec s (isAffineOpen_top (Spec (CommRingCat.of k)))
    U.property (show U.1 ≤ s ⁻¹ᵁ ⊤ by simp)
  rw [IsAffineOpen.fromSpec_top,Scheme.isoSpec_Spec_inv] at h
  change Spec.map ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ _) = _
  rw [Spec.map_comp,h]
  exact Category.assoc _ _ _

abbrev globalPunctured := pullback (globalTime s I) (torusInclusion k)

def puncturedToX : globalPunctured s I ⟶ X := pullback.fst _ _ ≫ globalToOriginal I

def puncturedToTorus : globalPunctured s I ⟶ torus k := pullback.snd _ _

def chartTorusTime (U : X.affineOpens) :
    Spec (CommRingCat.of (LaurentPolynomial (Γ(X,U.1)))) ⟶ torus k :=
  letI := (scalarRestriction s U).toAlgebra
  torusToTime

theorem chartTorusSquare (U : X.affineOpens) :
    IsPullback (torusToChart (I.ideal U)) (chartTorusTime s U) (chartTime s I U) (torusInclusion k) := by
  let _ := (scalarRestriction s U).toAlgebra
  exact torusChartCartesian (I.ideal U)

def torusChartLift (U : X.affineOpens) :
    Spec (CommRingCat.of (LaurentPolynomial (Γ(X,U.1)))) ⟶ globalPunctured s I :=
  pullback.lift (torusToChart (I.ideal U) ≫ (gluing I).cover.f U) (chartTorusTime s U)
    (by rw [Category.assoc,chart_globalTime]; exact (chartTorusSquare s I U).w)

@[reassoc (attr := simp)]
theorem torusChartLift_fst (U : X.affineOpens) :
    torusChartLift s I U ≫ pullback.fst _ _ = torusToChart (I.ideal U) ≫ (gluing I).cover.f U :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem torusChartLift_snd (U : X.affineOpens) :
    torusChartLift s I U ≫ puncturedToTorus s I = chartTorusTime s U :=
  pullback.lift_snd _ _ _

theorem torusChartOverOriginal (U : X.affineOpens) :
    IsPullback (torusBase (Γ(X,U.1)) ≫ U.2.isoSpec.inv) (torusChartLift s I U)
      U.1.ι (puncturedToX s I) := by
  have h : IsPullback (torusToChart (I.ideal U)) (torusChartLift s I U)
      ((gluing I).cover.f U) (pullback.fst (globalTime s I) (torusInclusion k)) := by
    apply IsPullback.of_bot (t := IsPullback.of_hasPullback (globalTime s I) (torusInclusion k))
    · change IsPullback _ (torusChartLift s I U ≫ puncturedToTorus s I)
        ((gluing I).cover.f U ≫ globalTime s I) _
      rw [torusChartLift_snd,chart_globalTime]
      exact chartTorusSquare s I U
    · exact (torusChartLift_fst s I U).symm
  have H := h.paste_horiz (chartIsPullback I U)
  rwa [← Category.assoc,torusToChart_original] at H

theorem torusAffineProduct (U : X.affineOpens) :
    IsPullback (torusBase (Γ(X,U.1)) ≫ U.2.isoSpec.inv) (chartTorusTime s U)
      (U.1.ι ≫ s) (torusBase k) := by
  let _ := (scalarRestriction s U).toAlgebra
  apply (torusProductCartesian (k := k) (R := Γ(X,U.1))).of_iso
    (.refl _) U.2.isoSpec.symm (.refl _) (.refl _)
  · simp
  · simp; rfl
  · simp only [Iso.refl_hom,Category.comp_id,Iso.symm_hom]
    exact scalarRestriction_spec s U
  · simp

/-- Over the parameter torus the entire deformation is the constant family X × Gₘ. -/
theorem puncturedCartesian :
    IsPullback (puncturedToX s I) (puncturedToTorus s I) s (torusBase k) := by
  apply Scheme.isPullback_of_openCover _ _ _ _ X.directedAffineCover
  intro U
  let H := (torusChartOverOriginal s I U).flip
  apply (torusAffineProduct s U).of_iso H.isoPullback (.refl _) (.refl _) (.refl _)
  · simp [Scheme.Cover.pullbackHom]
  · rw [Iso.refl_hom,Category.comp_id]
    change chartTorusTime s U = H.isoPullback.hom ≫ pullback.fst _ _ ≫ puncturedToTorus s I
    rw [← Category.assoc,H.isoPullback_hom_fst,torusChartLift_snd]
  · simp
  · simp

/-- The canonical global trivialization, preserving both projections. -/
def puncturedProductIso : globalPunctured s I ≅ pullback s (torusBase k) :=
  (puncturedCartesian s I).isoPullback

@[reassoc (attr := simp)]
theorem puncturedProductIso_fst :
    (puncturedProductIso s I).hom ≫ pullback.fst _ _ = puncturedToX s I :=
  (puncturedCartesian s I).isoPullback_hom_fst

@[reassoc (attr := simp)]
theorem puncturedProductIso_snd :
    (puncturedProductIso s I).hom ≫ pullback.snd _ _ = puncturedToTorus s I :=
  (puncturedCartesian s I).isoPullback_hom_snd

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
