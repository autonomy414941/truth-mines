/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.AffineCycleDimension
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ClosedCyclePush
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.CycleDimensionFunction
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.ResidueField

/-! # The residue-field dimension function of a scheme over a field
At a point use the actual morphism from the residue field spectrum into the
scheme and then to the base. This description commutes with every open chart.
-/

@[expose] public noncomputable section
open CategoryTheory _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open Algebra Cardinal Function Opposite

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u
variable {K : Type u} [Field K] {X Y : Scheme.{u}}

/-- The scalar map on a point's residue field corresponding to its composite
residue-point morphism to the base spectrum. -/
def pointScalar (f : X ⟶ Spec (.of K)) (x : X) : CommRingCat.of K ⟶ X.residueField x :=
  (Scheme.Spec.preimage (X.fromSpecResidueField x ≫ f)).unop

@[simp] theorem specMap_pointScalar (f : X ⟶ Spec (.of K)) (x : X) :
    Spec.map (pointScalar f x) = X.fromSpecResidueField x ≫ f :=
  Scheme.Spec.map_preimage _

/-- The scalar map to the actual residue field is functorial under a scheme morphism. -/
theorem pointScalar_comp (g : X ⟶ Y) (f : Y ⟶ Spec (.of K)) (x : X) :
    pointScalar f (g x) ≫ g.residueFieldMap x = pointScalar (g ≫ f) x := by
  apply Spec.map_inj.mp
  simp [Spec.map_comp]

private def trdegAlong {R : CommRingCat.{u}} (h : CommRingCat.of K ⟶ R) : Cardinal.{u} :=
  letI := h.hom.toAlgebra
  trdeg K R

private theorem trdegAlong_iso {R S : CommRingCat.{u}} (a : CommRingCat.of K ⟶ R)
    (b : CommRingCat.of K ⟶ S) (e : R ≅ S) (he : a ≫ e.hom = b) :
    trdegAlong a = trdegAlong b := by
  let := a.hom.toAlgebra
  let := b.hom.toAlgebra
  let g : R ≃ₐ[K] S := {e.commRingCatIsoToRingEquiv with
    commutes' := fun k => congrArg (fun h : CommRingCat.of K ⟶ S => h.hom k) he}
  exact g.trdeg_eq

/-- Transcendence degree of the actual residue field over the specified base field. -/
def pointTranscendenceDegree (f : X ⟶ Spec (.of K)) (x : X) : Cardinal.{u} :=
  letI := (pointScalar f x).hom.toAlgebra
  trdeg K (X.residueField x)

/-- A morphism inducing an isomorphism of the two point residue fields
preserves the transcendence degree over the common ground field. -/
theorem pointTranscendenceDegree_of_residueIso (g : X ⟶ Y)
    (f : Y ⟶ Spec (.of K)) (x : X) [IsIso (g.residueFieldMap x)] :
    pointTranscendenceDegree f (g x) = pointTranscendenceDegree (g ≫ f) x :=
  trdegAlong_iso _ _ (asIso (g.residueFieldMap x)) (pointScalar_comp g f x)

theorem pointTranscendenceDegree_open (g : X ⟶ Y) [IsOpenImmersion g]
    (f : Y ⟶ Spec (.of K)) (x : X) :
    pointTranscendenceDegree f (g x) = pointTranscendenceDegree (g ≫ f) x :=
  pointTranscendenceDegree_of_residueIso g f x

set_option backward.isDefEq.respectTransparency.types false in
/-- On an affine chart this is the ordinary transcendence degree of κ(𝔭). -/
theorem pointTranscendenceDegree_affine (R : CommRingCat.{u})
    (φ : CommRingCat.of K ⟶ R) (x : Spec R) :
    letI := φ.hom.toAlgebra
    pointTranscendenceDegree (Spec.map φ) x = trdeg K x.asIdeal.ResidueField := by
  let := φ.hom.toAlgebra
  let a : CommRingCat.of K ⟶ CommRingCat.of x.asIdeal.ResidueField :=
    CommRingCat.ofHom (algebraMap K x.asIdeal.ResidueField)
  have ha : a = φ ≫ CommRingCat.ofHom (algebraMap R x.asIdeal.ResidueField) := by
    ext k
    exact IsScalarTower.algebraMap_apply K R x.asIdeal.ResidueField k
  have he : a ≫ (Spec.residueFieldIso R x).inv = pointScalar (Spec.map φ) x := by
    apply Spec.map_inj.mp
    simp only [ha,Spec.map_comp,specMap_pointScalar]
    rw [← Category.assoc,Spec.map_residueFieldIso_inv_eq_fromSpecResidueField]
  exact (trdegAlong_iso a _ (Spec.residueFieldIso R x).symm he).symm


set_option backward.isDefEq.respectTransparency.types false in
private theorem affine_dimension_laws {R : CommRingCat.{u}} (f : Spec R ⟶ Spec (.of K))
    [LocallyOfFiniteType f] :
    (∀ x, pointTranscendenceDegree f x < ℵ₀) ∧
    StrictMono (pointTranscendenceDegree f) ∧
    ∀ {x y}, x ⋖ y → pointTranscendenceDegree f x + 1 = pointTranscendenceDegree f y := by
  obtain ⟨φ, rfl : Spec.map φ = f⟩ := Spec.homEquiv.symm.surjective f
  have hft : RingHom.FiniteType φ.hom := HasRingHomProperty.Spec_iff.mp ‹_›
  algebraize [φ.hom]
  let e := specOrderIsoPrimeSpectrum R
  constructor
  · intro x
    rw [pointTranscendenceDegree_affine]
    let p : PrimeSpectrum R := x
    change trdeg K p.asIdeal.ResidueField < ℵ₀
    rw [trdeg_primeResidueField]
    exact trdeg_lt_aleph0_of_finiteType
  constructor
  · intro x y h
    rw [pointTranscendenceDegree_affine, pointTranscendenceDegree_affine]
    exact trdeg_residueField_strictAnti K (a := OrderDual.ofDual (e y))
      (b := OrderDual.ofDual (e x)) (e.strictMono h)
  · intro x y h
    rw [pointTranscendenceDegree_affine, pointTranscendenceDegree_affine]
    exact trdeg_residueField_of_covBy K ((apply_covBy_apply_iff e).2 h).ofDual

/-- On a locally finite type scheme over a field, every residue field has
finite transcendence degree (it need not be finite type as an algebra). -/
theorem pointTranscendenceDegree_lt_aleph0 (f : X ⟶ Spec (.of K))
    [LocallyOfFiniteType f] (x : X) : pointTranscendenceDegree f x < ℵ₀ := by
  let j := X.affineOpenCover.f (X.affineOpenCover.idx x)
  obtain ⟨z,hz⟩ : x ∈ Set.range j := X.affineOpenCover.covers x
  rw [← hz, pointTranscendenceDegree_open]
  exact (affine_dimension_laws (j ≫ f)).1 z

private theorem local_pair {x y : X} (h : x ≤ y) :
    ∃ (R : CommRingCat.{u}) (j : Spec R ⟶ X) (_ : IsOpenImmersion j)
      (z w : Spec R), j z = x ∧ j w = y := by
  let j := X.affineOpenCover.f (X.affineOpenCover.idx x)
  have hx : x ∈ Set.range j := X.affineOpenCover.covers x
  have hy : y ∈ Set.range j :=
    (Scheme.le_iff_specializes.1 h).mem_open j.isOpenEmbedding.isOpen_range hx
  obtain ⟨z,hz⟩ := hx
  obtain ⟨w,hw⟩ := hy
  exact ⟨_,j,inferInstance,z,w,hz,hw⟩

/-- The canonical dimension function on a scheme locally of finite type
over a field. Its integer at a point is the transcendence degree of the
point's residue field, not a dimension supplied by the caller. -/
def CycleDimensionFunction.ofField (f : X ⟶ Spec (.of K))
    [LocallyOfFiniteType f] : CycleDimensionFunction X where
  dim x := (pointTranscendenceDegree f x).toNat
  strictMono := by
    intro x y h
    apply Nat.cast_lt.mpr
    apply (toNat_lt_iff_lt_of_lt_aleph0 (pointTranscendenceDegree_lt_aleph0 f x)
      (pointTranscendenceDegree_lt_aleph0 f y)).mpr
    obtain ⟨R,j,_,z,w,hz,hw⟩ := local_pair h.le
    rw [← hz, ← hw, pointTranscendenceDegree_open, pointTranscendenceDegree_open]
    apply (affine_dimension_laws (j ≫ f)).2.1
    apply (specializationEmbedding j).lt_iff_lt.mp
    simpa only [show (specializationEmbedding j) z = x from hz,
      show (specializationEmbedding j) w = y from hw] using h
  step := by
    intro x y h
    have hm : pointTranscendenceDegree f x + 1 = pointTranscendenceDegree f y := by
      obtain ⟨R,j,_,z,w,hz,hw⟩ := local_pair h.le
      rw [← hz, ← hw, pointTranscendenceDegree_open, pointTranscendenceDegree_open]
      apply (affine_dimension_laws (j ≫ f)).2.2
      apply CovBy.of_image (specializationEmbedding j)
      simpa only [show (specializationEmbedding j) z = x from hz,
        show (specializationEmbedding j) w = y from hw] using h
    rw [← hm, toNat_add (pointTranscendenceDegree_lt_aleph0 f x) (by simp)]
    simp

/-- The dimension computed on an open in its own right is precisely the
restriction of the ambient field dimension. -/
theorem ofField_onOpen (g : X ⟶ Y) [IsOpenImmersion g]
    (f : Y ⟶ Spec (.of K)) [LocallyOfFiniteType f] :
    (CycleDimensionFunction.ofField f).onOpen g = .ofField (g ≫ f) := by
  apply CycleDimensionFunction.ext
  intro x
  exact congrArg (fun t : Cardinal => (t.toNat : ℤ)) (pointTranscendenceDegree_open g f x)

/-- Closed immersion does not alter point residue fields, even for a
nonreduced source or target. -/
theorem ofField_onClosed (g : X ⟶ Y) [IsClosedImmersion g]
    (f : Y ⟶ Spec (.of K)) [LocallyOfFiniteType f] :
    (CycleDimensionFunction.ofField f).onClosed g = .ofField (g ≫ f) := by
  apply CycleDimensionFunction.ext
  intro x
  have : IsIso (g.residueFieldMap x) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (residueFieldMap_bijective g x)
  exact congrArg (fun t : Cardinal => (t.toNat : ℤ))
    (pointTranscendenceDegree_of_residueIso g f x)

/-- On an integral affine scheme the generic point has the transcendence degree
 of the coordinate domain over its ground field. -/
theorem affine_generic_trdeg (R : Type u) [CommRing R] [IsDomain R] [Algebra K R] :
    pointTranscendenceDegree (Spec.map (CommRingCat.ofHom (algebraMap K R))) (genericPoint (Spec (.of R))) =
      trdeg K R := by
  rw [pointTranscendenceDegree_affine, genericPoint_eq_bot_of_affine]
  exact (trdeg_primeResidueField K (⊥ : PrimeSpectrum R)).trans (AlgEquiv.quotientBot K R).trdeg_eq


end TruthMines.Core.AlgebraicGeometry.EtaleMotives
