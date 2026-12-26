/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.Functorial

/-! # Blowup charts given by affine coordinates

An open immersion from an affine spectrum identifies the intrinsic
pullback of the global blowup with the ordinary Rees Proj in those
coordinates. The ring of coordinates need not be presented as the
global sections of the source open. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace TruthMines.Core.AlgebraicGeometry.Blowup
universe u
variable {X Y : Scheme.{u}} {R : CommRingCat.{u}} (I : X.IdealSheafData)
/-- Transport of a blowup along equality of its actual defining ideals
commutes with its projection to the unchanged base. -/
@[reassoc (attr := simp)] theorem transport_projection {J K : X.IdealSheafData} (h : J = K) :
    (eqToIso (congrArg scheme h)).hom ≫ projection K = projection J := by
  subst K
  simp

variable (j : Spec R ⟶ X) (K : Ideal R) (e : centerOnSpec I j = K)
include e

/-- For an affine coordinate map the intrinsic Cartier condition is
exactly the existing native ring-theoretic test. -/
theorem cartierTest_coordinate (f : Y ⟶ Spec R) :
    CartierTest K f ↔ IsEffectiveCartierIdeal (I.comap (f ≫ j)) := by
  have he (V : Scheme.AffineOpenCover.{u} Y) (i : V.I₀) :
      centerOnSpec (I.comap (f ≫ j)) (V.f i) = K.map (Spec.preimage (V.f i ≫ f)).hom := by
    rw [centerOnSpec_comap,←Category.assoc,centerOnSpec_comp,e]
  unfold CartierTest IsEffectiveCartierIdeal
  simp only [he]

/-- Canonical morphism from the Rees Proj in the indicated coordinates. -/
def coordinateChartMap : overAffine K ⟶ scheme I :=
  (lift_unique I (blowupProjection K ≫ j)
    ((cartierTest_coordinate I j K e _).mp (exceptional_cartier K))).choose

@[reassoc (attr := simp)]
theorem coordinateChartMap_over : coordinateChartMap I j K e ≫ projection I = blowupProjection K ≫ j :=
  (lift_unique I _ ((cartierTest_coordinate I j K e _).mp (exceptional_cartier K))).choose_spec.1

theorem coordinateChart_square [Flat j] :
    IsPullback (coordinateChartMap I j K e) (blowupProjection K) (projection I) j := by
  let q := pullback.fst (projection I) j
  let p := pullback.snd (projection I) j
  have h : IsEffectiveCartierIdeal (I.comap (q ≫ projection I)) := by
    rw [Scheme.IdealSheafData.comap_comp]
    exact (exceptional_ideal_effective I).comap_flat q
  have H : CartierTest K p := (cartierTest_coordinate I j K e p).mpr
    ((pullback.condition (f := projection I) (g := j)) ▸ h)
  apply cartesian_of_terminal_lifts (coordinateChartMap_over I j K e) (universal K p H).exists
  · exact (lift_unique I _ h).unique
  · intro g hg
    exact (universal K _ (exceptional_cartier K)).unique hg (Category.id_comp _)

instance [IsOpenImmersion j] : IsOpenImmersion (coordinateChartMap I j K e) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) (coordinateChart_square I j K e).flip inferInstance

end TruthMines.Core.AlgebraicGeometry.Blowup
end
