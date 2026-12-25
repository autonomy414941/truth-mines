/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.Deformation.CenterProduct

/-! # Both fibres of the distinguished closed family of centres -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
@[expose] public noncomputable section
namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u

def zeroOnLine (R : Type u) [CommRing R] : Spec (CommRingCat.of R) ⟶ polynomialScheme R :=
  Spec.map (CommRingCat.ofHom (Polynomial.constantCoeff (R := R)))

@[reassoc (attr := simp)] theorem zeroOnLine_projection (R : Type u) [CommRing R] :
    zeroOnLine R ≫ polynomialProjection R = 𝟙 _ := by
  rw [zeroOnLine,polynomialProjection,← Spec.map_comp,← Spec.map_id]
  apply congrArg Spec.map
  exact CommRingCat.hom_ext (RingHom.ext fun _ ↦ Polynomial.coeff_C_zero)

@[reassoc (attr := simp)] theorem zeroOnLine_natural {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) : zeroOnLine S ≫ polynomialTransition f =
      Spec.map (CommRingCat.ofHom f) ≫ zeroOnLine R := by
  simp only [zeroOnLine,polynomialTransition,← Spec.map_comp]
  apply congrArg Spec.map
  exact CommRingCat.hom_ext (RingHom.ext fun p ↦ Polynomial.coeff_map f 0)

@[reassoc (attr := simp)] theorem baseOrigin_inclusion (k : Type u) [CommRing k] :
    (originBaseIso k).inv ≫ originInclusion k = zeroOnLine k := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]; apply congrArg Spec.map
  apply CommRingCat.hom_ext; apply RingHom.ext; intro p
  change p.eval 0 = p.coeff 0
  exact (Polynomial.coeff_zero_eq_eval_zero p).symm

variable {X : Scheme.{u}} (I : X.IdealSheafData) {k : Type u} [CommRing k]
  (s : X ⟶ Spec (CommRingCat.of k))
local instance : Quiver.IsThin (gluing I).cover.I₀ := inferInstanceAs (Quiver.IsThin X.affineOpens)

def centerAtZero : I.subscheme ⟶ globalCenterFamily I :=
  (centerProductCartesian I s).lift (𝟙 _) (I.subschemeι ≫ s ≫ zeroOnLine k) (by simp)

@[reassoc (attr := simp)] theorem centerAtZero_projection :
    centerAtZero I s ≫ globalCenterProjection I = 𝟙 _ :=
  (centerProductCartesian I s).lift_fst _ _ _

@[reassoc (attr := simp)] theorem centerAtZero_time :
    centerAtZero I s ≫ globalCenterTime I s = I.subschemeι ≫ s ≫ zeroOnLine k :=
  (centerProductCartesian I s).lift_snd _ _ _

/-- The section of the cone induced by restriction at zero of the distinguished closed family. -/
def normalZeroSection : I.subscheme ⟶ globalNormalCone I :=
  (normalConeOriginCartesian I s).lift (centerAtZero I s ≫ globalCenterInclusion I)
    (I.subschemeι ≫ s ≫ (originBaseIso k).inv) (by
      rw [Category.assoc]
      change centerAtZero I s ≫ globalCenterTime I s = _
      simp)

@[reassoc (attr := simp)] theorem normalZeroSection_inclusion :
    normalZeroSection I s ≫ globalConeInclusion I = centerAtZero I s ≫ globalCenterInclusion I :=
  (normalConeOriginCartesian I s).lift_fst _ _ _

@[reassoc (attr := simp)] theorem normalZeroSection_projection :
    normalZeroSection I s ≫ normalConeToCenter I = 𝟙 _ := by
  apply (cancel_mono I.subschemeι).mp
  rw [Category.id_comp,Category.assoc,normalConeToCenter_ambient,normalZeroSection_inclusion_assoc,
    ← globalCenterProjection_ambient,centerAtZero_projection_assoc]

theorem centerAtZero_chart (U : X.affineOpens) :
    I.subschemeCover.f U ≫ centerAtZero I s =
      zeroOnLine _ ≫ (centerGluing I).cover.f U := by
  apply (centerProductCartesian I s).hom_ext
  · rw [Category.assoc,centerAtZero_projection,Category.comp_id,Category.assoc,chart_globalCenterProjection]
    change _ = zeroOnLine _ ≫ polynomialProjection _ ≫ _
    simp
  · rw [Category.assoc,centerAtZero_time,Category.assoc,chart_globalCenterTime,zeroOnLine_natural,
      centerScalar_spec]
    simp [Category.assoc]

/-- On each affine chart the global section is exactly the degree-zero augmentation of the
associated graded ring; thus no arbitrary section of an abstractly isomorphic fibre is used. -/
theorem normalZeroSection_chart (U : X.affineOpens) :
    I.subschemeCover.f U ≫ normalZeroSection I s =
      Spec.map (CommRingCat.ofHom (coneAugmentation (I.ideal U))) ≫ (coneGluing I).cover.f U := by
  apply (cancel_mono (globalConeInclusion I)).mp
  rw [Category.assoc,normalZeroSection_inclusion,← Category.assoc,centerAtZero_chart,Category.assoc,
    ← (centerChartCartesian I U).w,Category.assoc,← (coneChartCartesian I U).w,
    ← Category.assoc,← Category.assoc (Spec.map _)]
  apply congrArg (fun m ↦ m ≫ (gluing I).cover.f U)
  simp only [zeroOnLine,centerInclusion,coneInclusion,← Spec.map_comp]
  apply congrArg Spec.map
  exact CommRingCat.hom_ext (RingHom.ext (centerPolynomial_at_zero (I.ideal U)))

abbrev centerTorus := pullback (I.subschemeι ≫ s) (torusBase k)

def centerAtTorus : centerTorus I s ⟶ globalCenterFamily I :=
  (centerProductCartesian I s).lift (pullback.fst _ _) (pullback.snd _ _ ≫ torusInclusion k) (by
    rw [Category.assoc]
    have eq : torusInclusion k ≫ polynomialProjection k = torusBase k := by
      rw [torusInclusion,polynomialProjection,torusBase,← Spec.map_comp]
      apply congrArg Spec.map
      exact CommRingCat.hom_ext (RingHom.ext fun a ↦ Polynomial.toLaurent_C a)
    rw [eq]; exact pullback.condition)

def centerTorusInclusion : centerTorus I s ⟶ globalPunctured s I :=
  pullback.lift (centerAtTorus I s ≫ globalCenterInclusion I) (pullback.snd _ _) (by
    rw [Category.assoc]
    exact (centerProductCartesian I s).lift_snd _ _ _)

/-- In the global product trivialization of the deformation over the parameter torus
the distinguished closed embedding is precisely the product of the original embedding with identity. -/
theorem centerTorusInclusion_product :
    centerTorusInclusion I s ≫ (puncturedProductIso s I).hom =
      pullback.map (I.subschemeι ≫ s) (torusBase k) s (torusBase k)
        I.subschemeι (𝟙 _) (𝟙 _) (by simp) (by simp) := by
  apply pullback.hom_ext
  · simp only [Category.assoc,puncturedProductIso_fst,pullback.map,pullback.lift_fst]
    change centerTorusInclusion I s ≫ pullback.fst _ _ ≫ globalToOriginal I = _
    rw [centerTorusInclusion,pullback.lift_fst_assoc,Category.assoc,← globalCenterProjection_ambient,
      ← Category.assoc]
    apply congrArg (fun m ↦ m ≫ I.subschemeι)
    exact (centerProductCartesian I s).lift_fst _ _ _
  · simp [centerTorusInclusion,puncturedToTorus]

end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
