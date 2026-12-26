/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.CoordinateChart
public import TruthMines.Core.AlgebraicGeometry.Blowup.ExceptionalDivisor
public import TruthMines.Core.AlgebraicGeometry.Blowup.ReesQuotient

/-! # Closed transforms over a closed base

For a closed immersion, the functorial blowup map is a closed immersion,
even when the closed subscheme is not flat and the blowup does not commute
with the base change. This is the geometric strict-transform comparison
for a closed base immersion in Stacks, Lemma 31.34.2(1). -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace TruthMines.Core.AlgebraicGeometry.Blowup
universe u
variable {X Y : Scheme.{u}} (I : X.IdealSheafData) (f : Y ⟶ X)

private theorem comparison_chart {R S : CommRingCat.{u}} (φ : R ⟶ S)
    (j : Spec R ⟶ X) (k : Spec S ⟶ Y) [IsOpenImmersion k]
    (sq : IsPullback (Spec.map φ) k j f) (K : Ideal R) (e : centerOnSpec I j = K)
    (c : overAffine K ⟶ scheme I)
    (s : IsPullback (blowupProjection K) c j (projection I)) :
    ∃ (v : overAffine (K.map φ.hom) ⟶ scheme (I.comap f)),
      IsPullback (compareTo K φ.hom (K.map φ.hom) rfl) v c (baseChangeMap I f) := by
  let L := K.map φ.hom
  have e' : centerOnSpec (I.comap f) k = L := by
    rw [centerOnSpec_comap,←sq.w,centerOnSpec_comp,e,Spec.preimage_map]
  let v := coordinateChartMap (I.comap f) k L e'
  refine ⟨v,IsPullback.of_right (t := s) ?_ ?_⟩
  · rw [compareTo_projection,baseChangeMap_projection]
    exact (coordinateChart_square (I.comap f) k L e').flip.paste_horiz sq
  · have hp : IsEffectiveCartierIdeal (I.comap (v ≫ projection (I.comap f) ≫ f)) := by
      rw [←Category.assoc,Scheme.IdealSheafData.comap_comp,Scheme.IdealSheafData.comap_comp]
      exact (exceptional_ideal_effective (I.comap f)).comap_flat v
    apply (lift_unique I _ hp).unique
    · rw [Category.assoc,←s.w,←Category.assoc,compareTo_projection,CommRingCat.ofHom_hom,Category.assoc,
        sq.w,←Category.assoc,←coordinateChartMap_over (I.comap f) k L e',Category.assoc]
    · simp

/-- Blowups give a closed immersion over every closed immersion of
bases, without assuming that the square of blowups is Cartesian. -/
theorem closed_base_comparison [IsClosedImmersion f] :
    IsClosedImmersion (baseChangeMap I f) := by
  apply (IsZariskiLocalAtTarget.iff_of_openCover (P := @IsClosedImmersion)
    (relativeReesData I).cover).mpr
  intro U
  let j := U.property.fromSpec
  let t := pullback.fst f j
  let u := pullback.snd f j
  obtain ⟨J,a,ha⟩ := (IsClosedImmersion.Spec_iff (f := u)).mp inferInstance
  let φ := CommRingCat.ofHom (Ideal.Quotient.mk J)
  let k := a.inv ≫ t
  have sq : IsPullback (Spec.map φ) k j f := by
    apply (IsPullback.of_hasPullback f j).flip.of_iso a (.refl _) (.refl _) (.refl _)
    · simpa [u,φ] using ha
    · simp [k,t]
    · simp
    · simp
  obtain ⟨v,S⟩ := comparison_chart I f φ j k sq (I.ideal U)
    (centerOnSpec_fromSpec I U) _ (affineSquare_overSpec I U)
  change IsClosedImmersion (pullback.snd (baseChangeMap I f) ((relativeReesData I).cover.f U))
  rw [←S.flip.isoPullback_inv_snd]
  let : IsClosedImmersion (compareTo (I.ideal U) φ.hom ((I.ideal U).map φ.hom) rfl) :=
    compareTo_closed_of_surjective _ _ _ _ Ideal.Quotient.mk_surjective
  infer_instance

end TruthMines.Core.AlgebraicGeometry.Blowup
end
