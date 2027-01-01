/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpaceCharts
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-! # Projective space, its affine-space cover, and its structural map

These are schemes, not projective points over a field. On each chart the structural
map is the inclusion of scalars in the polynomial ring in the other coordinates. -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory HomogeneousLocalization

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpace

universe u
variable (ι R : Type u) [CommRing R]
attribute [local instance] MvPolynomial.gradedAlgebra

abbrev scheme := Proj (homogeneous R ι)

def scalarZero : R →+* homogeneous R ι 0 where
  toFun r := ⟨MvPolynomial.C r,MvPolynomial.isHomogeneous_C ι r⟩
  map_zero' := Subtype.ext (map_zero _)
  map_one' := Subtype.ext (map_one _)
  map_add' r s := Subtype.ext (map_add _ r s)
  map_mul' r s := Subtype.ext (map_mul _ r s)

theorem scalarZero_bijective : Function.Bijective (scalarZero ι R) := by
  refine ⟨fun _ _ h ↦ MvPolynomial.C_injective ι R (congrArg Subtype.val h),?_⟩
  intro p
  exact ⟨p.val.coeff 0,Subtype.ext (MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
    ((MvPolynomial.totalDegree_zero_iff_isHomogeneous ι).mpr p.prop)).symm⟩

/-- The projection of the scheme of homogeneous lines (one-dimensional quotients). -/
def projection : scheme ι R ⟶ Spec (.of R) :=
  Proj.toSpecZero (homogeneous R ι) ≫ Spec.map (CommRingCat.ofHom (scalarZero ι R))

private theorem variables_generate :
    Algebra.adjoin (homogeneous R ι 0) (Set.range (MvPolynomial.X : ι → MvPolynomial ι R)) = ⊤ := by
  apply eq_top_iff.mpr
  intro p hpTop
  clear hpTop
  induction p using MvPolynomial.induction_on with
  | C a => exact (Algebra.adjoin (homogeneous R ι 0) (Set.range _)).algebraMap_mem (scalarZero ι R a)
  | add p q hp hq => exact add_mem hp hq
  | mul_X p j hp => exact mul_mem hp (Algebra.subset_adjoin ⟨j,rfl⟩)

private instance [Fintype ι] : Algebra.FiniteType (homogeneous R ι 0) (MvPolynomial ι R) := by
  classical
  refine ⟨⟨Finset.univ.image MvPolynomial.X,?_⟩⟩
  simpa only [Finset.coe_image,Finset.coe_univ,Set.image_univ] using variables_generate ι R

instance [Fintype ι] : IsProper (projection ι R) := by
  let : IsIso (CommRingCat.ofHom (scalarZero ι R)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (scalarZero_bijective ι R)
  unfold projection
  infer_instance

/-- The projective-space bundle of the free module over a scheme over the coefficient ring. -/
abbrev over {X : Scheme.{u}} (s : X ⟶ Spec (.of R)) := Limits.pullback (projection ι R) s

abbrev overProjection {X : Scheme.{u}} (s : X ⟶ Spec (.of R)) : over ι R s ⟶ X :=
  Limits.pullback.snd _ s

variable {ι}
abbrev openChart (i : ι) := Proj.basicOpen (homogeneous R ι) (MvPolynomial.X i)

theorem cover : ⨆ i : ι, openChart R i = ⊤ :=
  Proj.iSup_basicOpen_eq_top' _ _ (fun i ↦ ⟨1,MvPolynomial.isHomogeneous_X R i⟩) (variables_generate ι R)

variable [Fintype ι] [DecidableEq ι]

/-- The chart of relative dimension `card ι - 1` with all other coordinates divided by `Xᵢ`. -/
def openChartIso (i : ι) : (openChart R i).toScheme ≅ Spec (.of (chartRing R i)) :=
  Proj.basicOpenIsoSpec _ _ (MvPolynomial.isHomogeneous_X R i) zero_lt_one ≪≫
    (Scheme.Spec.mapIso (chartEquiv R i).toCommRingCatIso.op).symm

def chartMap (i : ι) : Spec (.of (chartRing R i)) ⟶ scheme ι R :=
  (openChartIso R i).inv ≫ (openChart R i).ι

instance (i : ι) : IsOpenImmersion (chartMap R i) := by unfold chartMap; infer_instance

theorem chartMap_range (i : ι) : (chartMap R i).opensRange = openChart R i :=
  (Scheme.Hom.opensRange_comp_of_isIso (openChartIso R i).inv (openChart R i).ι).trans
    (openChart R i).opensRange_ι

private theorem chartEquiv_fromZero (i : ι) (a : R) :
    chartEquiv R i (fromZeroRingHom _ _ (scalarZero ι R a)) = MvPolynomial.C a := by
  change dehomogenize R i _ = _
  let h := MvPolynomial.isHomogeneous_X R i
  have he : fromZeroRingHom (homogeneous R ι) (Submonoid.powers (MvPolynomial.X i)) (scalarZero ι R a) =
      Away.mk _ h 0 (MvPolynomial.C a) (by simp) := by
    apply HomogeneousLocalization.val_injective
    apply congrArg (fun d : Submonoid.powers (MvPolynomial.X i : MvPolynomial ι R) ↦ Localization.mk (MvPolynomial.C a) d)
    exact Subtype.ext (pow_zero _).symm
  rw [he,dehomogenize_mk]
  simp [evaluateChart]

theorem chartMap_projection (i : ι) : chartMap R i ≫ projection ι R =
    Spec.map (CommRingCat.ofHom (MvPolynomial.C : R →+* chartRing R i)) := by
  let e := Scheme.Spec.mapIso (chartEquiv R i).toCommRingCatIso.op
  have h : chartMap R i = e.hom ≫ Proj.awayι (homogeneous R ι) _ (MvPolynomial.isHomogeneous_X R i) zero_lt_one := by
    simp only [chartMap,openChartIso,Iso.trans_inv,Iso.symm_inv,Proj.awayι,Category.assoc,e]
  rw [h,projection,Category.assoc,Proj.awayι_toSpecZero_assoc _ _ (MvPolynomial.isHomogeneous_X R i) zero_lt_one]
  change Spec.map (CommRingCat.ofHom (chartEquiv R i).toRingHom) ≫ _ = _
  simp only [← Spec.map_comp,← CommRingCat.ofHom_comp]
  exact congrArg (fun φ : R →+* chartRing R i ↦ Spec.map (CommRingCat.ofHom φ))
    (RingHom.ext fun a ↦ chartEquiv_fromZero R i a)

set_option backward.isDefEq.respectTransparency false in
/-- Relative projective space is flat over an arbitrary coefficient ring. -/
instance : Flat (projection ι R) := by
  let 𝒰 := (scheme ι R).openCoverOfIsOpenCover (openChart R) (cover (ι := ι) R)
  refine (IsZariskiLocalAtSource.iff_of_openCover 𝒰).mpr fun j ↦ ?_
  let i : ι := j
  change Flat ((openChart R i).ι ≫ projection ι R)
  apply (MorphismProperty.cancel_left_of_respectsIso @Flat (openChartIso R i).inv _).mp
  rw [← Category.assoc]
  change Flat (chartMap R i ≫ projection ι R)
  rw [chartMap_projection,Flat.SpecMap_iff]
  exact RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat R (chartRing R i))

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpace
