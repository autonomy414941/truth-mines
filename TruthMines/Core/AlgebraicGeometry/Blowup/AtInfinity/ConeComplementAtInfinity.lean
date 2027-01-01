/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity.InfinityComparisonCharts

/-! # The whole normal cone is the open complement at infinity

Stacks 42.53(7). In the exceptional divisor of the projective blowup
family, removing the strict exceptional divisor recovers the full affine
normal cone, not its complement of the vertex, even for a nonreduced
and nonregular centre. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry
open TruthMines.Core.AlgebraicGeometry.EtaleMotives NormalDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
universe u
variable {X : Scheme.{u}} (I : X.IdealSheafData)
local notation "J" => I.map (infinitySection X)

abbrev toOriginal : infinityBlowup I ⟶ X :=
  projection J ≫ ProjectiveSpace.overProjection _ _ X.toSpecΓ

@[reassoc] theorem deformation_original :
    extendedDeformationInInfinity I ≫ toOriginal I = globalToOriginal I := by
  rw [toOriginal,←Category.assoc,extendedDeformationInInfinity_over,Category.assoc,
    infinityChart_over,relativeTime_over]

@[reassoc] theorem strict_original :
    strictInInfinity I ≫ toOriginal I = projection I := by
  rw [toOriginal,←Category.assoc,strictInInfinity_over,Category.assoc,infinitySection_over,
    Category.comp_id]

private theorem deformation_over_strict_point (d : globalDeformation I) (s : scheme I)
    (h : extendedDeformationInInfinity I d = strictInInfinity I s) :
    globalToOriginal I d = projection I s := by
  exact (congrArg (fun m : globalDeformation I ⟶ X ↦ m d) (deformation_original I)).symm.trans
    ((congrArg (toOriginal I) h).trans
      (congrArg (fun m : scheme I ⟶ X ↦ m s) (strict_original I)))

private theorem deformation_on_strict_base_chart (U : X.affineOpens)
    (s : overAffine (I.ideal U)) (d : globalDeformation I)
    (h : extendedDeformationInInfinity I d = strictInInfinity I ((relativeReesData I).cover.f U s)) :
    d ∈ Set.range ((gluing I).cover.f U) := by
  have H : projection I ((relativeReesData I).cover.f U s) ∈ Set.range U.val.ι :=
    (Set.ext_iff.mp (range_of_pullback_square (affineSquare I U).flip) _).mp ⟨s,rfl⟩
  apply (Set.ext_iff.mp (range_of_pullback_square (chartIsPullback I U).flip) d).mpr
  change globalToOriginal I d ∈ Set.range U.val.ι
  exact (deformation_over_strict_point I d _ h) ▸ H

theorem square_apply {A B C D : Scheme.{u}} {f : A ⟶ B} {g : B ⟶ D}
    {h : A ⟶ C} {j : C ⟶ D} (e : f ≫ g = h ≫ j) (a : A) :
    g (f a) = j (h a) :=
  (Scheme.Hom.comp_apply f g a).symm.trans
    ((congrArg (fun q : A ⟶ D ↦ q a) e).trans (Scheme.Hom.comp_apply h j a))

private theorem local_dichotomy {R : Type u} [CommRing R] (K : Ideal R) :
    Set.range (affineStrictInclusion K) = (Set.range (deformationInclusion K))ᶜ := by
  rw [affineStrict_range,Scheme.Hom.coe_opensRange]

private theorem chart_images_disjoint (U : X.affineOpens)
    (s : overAffine (I.ideal U)) (d : deformationScheme (I.ideal U)) :
    extendedDeformationInInfinity I ((gluing I).cover.f U d) ≠
      strictInInfinity I ((relativeReesData I).cover.f U s) := by
  intro h
  have hd := square_apply (deformationInInfinity_chart I U) d
  have hs := square_apply (strictInInfinity_chart I U) s
  have eq := (infinityReesChart I U).isOpenEmbedding.injective (hd.symm.trans (h.trans hs))
  exact ((Set.ext_iff.mp (local_dichotomy (I.ideal U)) _).mp ⟨s,rfl⟩) ⟨d,eq⟩

theorem strict_disjoint_deformation :
    Disjoint (Set.range (strictInInfinity I)) (Set.range (extendedDeformationInInfinity I)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨s,rfl⟩ ⟨d,hd⟩
  obtain ⟨U,s',hs⟩ := (relativeReesData I).cover.exists_eq s
  have h := hd.trans (congrArg (strictInInfinity I) hs.symm)
  obtain ⟨d',hd'⟩ := deformation_on_strict_base_chart I U s' d h
  exact chart_images_disjoint I U s' d' ((congrArg (extendedDeformationInInfinity I) hd').trans h)

/-- The exceptional completion is naturally a scheme over the original
closed centre, not merely over the ambient projective line. -/
def exceptionalToOldCenter : exceptional J ⟶ I.subscheme :=
  divisorOverCenter J ≫ (asIso (I.subschemeι ≫ infinitySection X).toImage).inv

@[reassoc] theorem exceptionalToOldCenter_over :
    divisorInBlowup J ≫ projection J =
      exceptionalToOldCenter I ≫ I.subschemeι ≫ infinitySection X := by
  let p := I.subschemeι ≫ infinitySection X
  have ev : (asIso p.toImage).inv ≫ p = p.imageι := by
    calc
      _ = (asIso p.toImage).inv ≫ (p.toImage ≫ p.imageι) :=
        congrArg ((asIso p.toImage).inv ≫ ·) p.toImage_imageι.symm
      _ = p.imageι := IsIso.inv_hom_id_assoc ..
  change _ = (divisorOverCenter J ≫ (asIso p.toImage).inv) ≫ p
  rw [Category.assoc,ev]
  exact pullback.condition

private theorem over_infinity (y : exceptional J) :
    ∃ x : X, projection J (divisorInBlowup J y) = infinitySection X x :=
  ⟨I.subschemeι (exceptionalToOldCenter I y),square_apply (exceptionalToOldCenter_over I) y⟩

theorem exceptional_covered (y : exceptional J) :
    ∃ (U : X.affineOpens) (b : overAffine (center (I.ideal U))),
      infinityReesChart I U b = divisorInBlowup J y := by
  obtain ⟨x,ex⟩ := over_infinity I y
  obtain ⟨U,v,ev⟩ := X.directedAffineCover.exists_eq x
  let z := U.property.isoSpec.hom v
  have hz : U.property.fromSpec z = x := by
    change U.val.ι (U.property.isoSpec.inv (U.property.isoSpec.hom v)) = x
    have h := congrArg (fun m : U.val.toScheme ⟶ U.val.toScheme ↦ m v) U.property.isoSpec.hom_inv_id
    exact (congrArg U.val.ι h).trans ev
  let s := Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0:Γ(X,U.val)))) z
  have hs : infinityBaseChart U s = infinitySection X x := by
    have ec := congrArg (fun m ↦ m z) (zero_in_infinityBaseChart U)
    exact ec.trans (congrArg (infinitySection X) hz)
  refine ⟨U,?_⟩
  apply (Set.ext_iff.mp (range_of_pullback_square (infinityReesChart_square I U)) _).mpr
  exact ⟨s,hs.trans ex.symm⟩

private theorem cone_mem (e : exceptional J) :
    e ∈ Set.range (coneInExceptional I) ↔ divisorInBlowup J e ∈ Set.range (extendedDeformationInInfinity I) :=
  Set.ext_iff.mp (range_of_pullback_square (coneInExceptional_cartesian I).flip) e

private theorem strict_mem (e : exceptional J) :
    e ∈ Set.range (strictExceptionalInclusion I) ↔ divisorInBlowup J e ∈ Set.range (strictInInfinity I) :=
  Set.ext_iff.mp (range_of_pullback_square (strictExceptional_cartesian I).flip) e

private theorem range_of_square_image {A B C D : Scheme.{u}} {f : A ⟶ B} {g : B ⟶ D}
    {h : A ⟶ C} {j : C ⟶ D} (e : f ≫ g = h ≫ j) (b : C)
    (hb : b ∈ Set.range h) : j b ∈ Set.range g := by
  obtain ⟨a,rfl⟩ := hb
  exact ⟨f a,square_apply e a⟩

private theorem chart_alternative (U : X.affineOpens) (b : overAffine (center (I.ideal U))) :
    infinityReesChart I U b ∈ Set.range (strictInInfinity I) ∨
      infinityReesChart I U b ∈ Set.range (extendedDeformationInInfinity I) := by
  by_cases hb : b ∈ Set.range (deformationInclusion (I.ideal U))
  · exact Or.inr (range_of_square_image (deformationInInfinity_chart I U) b hb)
  · exact Or.inl (range_of_square_image (strictInInfinity_chart I U) b
      ((Set.ext_iff.mp (local_dichotomy (I.ideal U)) b).mpr hb))

/-- This is the complement of the intersection with the strict
transform inside the exceptional divisor of the **global** blowup. -/
theorem coneInExceptional_range :
    Set.range (coneInExceptional I) = (Set.range (strictExceptionalInclusion I))ᶜ := by
  ext e
  change e ∈ Set.range (coneInExceptional I) ↔ e ∉ Set.range (strictExceptionalInclusion I)
  rw [cone_mem,strict_mem]
  constructor
  · intro h hs
    exact (Set.disjoint_left.mp (strict_disjoint_deformation I)) hs h
  · intro hn
    obtain ⟨U,b,hb⟩ := exceptional_covered I e
    exact ((hb ▸ chart_alternative I U b) : divisorInBlowup J e ∈ Set.range (strictInInfinity I) ∨
      divisorInBlowup J e ∈ Set.range (extendedDeformationInInfinity I)).resolve_left hn

/-- Scheme-valued identification of the actual open complement with
the actual affine normal cone of the original closed centre. -/
def exceptionalComplementIso :
    globalNormalCone I ≅ Scheme.Opens.toScheme (X := exceptional J) (⟨(Set.range (strictExceptionalInclusion I))ᶜ,
      (strictExceptionalInclusion I).isClosedEmbedding.isClosed_range.isOpen_compl⟩ :
        (exceptional J).Opens) :=
  IsOpenImmersion.isoOfRangeEq (coneInExceptional I) (Scheme.Opens.ι _)
    (by simpa using coneInExceptional_range I)

@[reassoc (attr := simp)] theorem exceptionalComplementIso_ι :
    (exceptionalComplementIso I).hom ≫ Scheme.Opens.ι _ = coneInExceptional I :=
  IsOpenImmersion.isoOfRangeEq_hom_fac ..

end TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
end
