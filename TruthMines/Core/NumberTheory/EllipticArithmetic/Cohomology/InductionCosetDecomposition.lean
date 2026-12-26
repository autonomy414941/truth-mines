/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.RepresentationTheory.Induced
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Mathlib.LinearAlgebra.Finsupp.LSum

/-! The actual induced representation along any subgroup inclusion
is, as a coefficient module, a direct sum indexed by right cosets.
This makes restriction preserve injectives and is the coefficient
mechanism for the ordinary Hochschild–Serre spectral sequence. -/

@[expose] public noncomputable section

open CategoryTheory Representation TensorProduct
open scoped MonoidAlgebra

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] (N : Subgroup G)

set_option backward.isDefEq.respectTransparency false

/-- The genuine space of right cosets. -/
abbrev InductionRightCosets := Quotient (QuotientGroup.rightRel N)

/-- Choose one representative of each right coset. -/
def inductionCosetRep (q : InductionRightCosets N) : G :=
  Classical.choose (Quotient.mk_surjective (s := QuotientGroup.rightRel N) q)

@[simp]
theorem inductionCosetRep_mk (q : InductionRightCosets N) :
    Quotient.mk (QuotientGroup.rightRel N) (inductionCosetRep N q) = q :=
  Classical.choose_spec (Quotient.mk_surjective (s := QuotientGroup.rightRel N) q)

theorem inductionCosetMk_mul (s : N) (g : G) :
    Quotient.mk (QuotientGroup.rightRel N) ((s : G)*g) = Quotient.mk (QuotientGroup.rightRel N) g :=
  Quotient.sound (QuotientGroup.rightRel_apply.2 (by simp))

/-- The subgroup coordinate of a group element relative to the
chosen representative of its right coset. -/
def inductionCosetCoordinate (g : G) : N :=
  ⟨g * (inductionCosetRep N (Quotient.mk (QuotientGroup.rightRel N) g))⁻¹,
    QuotientGroup.rightRel_apply.1
      (Quotient.exact (inductionCosetRep_mk N (Quotient.mk (QuotientGroup.rightRel N) g)))⟩

@[simp]
theorem inductionCosetCoordinate_rep (q : InductionRightCosets N) :
    inductionCosetCoordinate N (inductionCosetRep N q) = 1 := by
  ext
  simp [inductionCosetCoordinate]

theorem inductionCosetCoordinate_mul (s : N) (g : G) :
    inductionCosetCoordinate N ((s : G)*g) = s * inductionCosetCoordinate N g := by
  ext
  simp [inductionCosetCoordinate, inductionCosetMk_mul, mul_assoc]

theorem inductionCosetCoordinate_mul_rep (g : G) :
    (inductionCosetCoordinate N g : G) * inductionCosetRep N (Quotient.mk (QuotientGroup.rightRel N) g) = g := by
  simp [inductionCosetCoordinate]

variable (A : Rep.{u} k N)

/-- The linear map on a generator of the standard coinvariant
model of subgroup induction. -/
def inductionCosetGenerator (g : G) : A →ₗ[k] (InductionRightCosets N →₀ A) :=
  Finsupp.lsingle (Quotient.mk (QuotientGroup.rightRel N) g) ∘ₗ A.ρ (inductionCosetCoordinate N g)⁻¹

/-- The linear map on the native tensor product, before imposing the
native coinvariant relation. -/
def inductionCosetTensorMap : k[G] ⊗[k] A →ₗ[k] (InductionRightCosets N →₀ A) :=
  TensorProduct.lift ((Finsupp.lift _ k G (inductionCosetGenerator N A)) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)

@[simp]
theorem inductionCosetTensorMap_generator (g : G) (a : A) :
    inductionCosetTensorMap N A ((MonoidAlgebra.single g 1) ⊗ₜ[k] a) =
      Finsupp.single (Quotient.mk (QuotientGroup.rightRel N) g) (A.ρ (inductionCosetCoordinate N g)⁻¹ a) := by
  simp [inductionCosetTensorMap, inductionCosetGenerator]

/-- Descend the actual tensor map through the native coinvariant
relation and hence through the genuine induced representation. -/
def inductionCosetMap :
    Representation.IndV N.subtype A.ρ →ₗ[k] (InductionRightCosets N →₀ A) :=
  Representation.Coinvariants.lift _ (inductionCosetTensorMap N A) (by
    intro s
    apply TensorProduct.ext
    apply MonoidAlgebra.lhom_ext'
    intro g
    apply LinearMap.ext_ring
    apply LinearMap.ext
    intro a
    change inductionCosetTensorMap N A
      (((Representation.leftRegular k G) (s : G) (MonoidAlgebra.single g 1)) ⊗ₜ[k] A.ρ s a) =
      inductionCosetTensorMap N A ((MonoidAlgebra.single g 1) ⊗ₜ[k] a)
    simp only [Representation.ofMulAction_single, smul_eq_mul, inductionCosetTensorMap_generator,
      inductionCosetCoordinate_mul, inductionCosetMk_mul, mul_inv_rev, map_mul, Module.End.mul_apply]
    have hs : A.ρ s⁻¹ (A.ρ s a) = a := by
      calc
        A.ρ s⁻¹ (A.ρ s a) = A.ρ (s⁻¹ * s) a := by rw [map_mul]; rfl
        _ = a := by simp
    rw [hs])


@[simp]
theorem inductionCosetMap_mk (g : G) (a : A) :
    inductionCosetMap N A (Representation.IndV.mk N.subtype A.ρ g a) =
      Finsupp.single (Quotient.mk (QuotientGroup.rightRel N) g) (A.ρ (inductionCosetCoordinate N g)⁻¹ a) := by
  change inductionCosetMap N A
    (Representation.Coinvariants.mk _ ((MonoidAlgebra.single g 1) ⊗ₜ[k] a)) = _
  unfold inductionCosetMap
  rw [Representation.Coinvariants.lift_mk, inductionCosetTensorMap_generator]

/-- The inverse map on the actual direct sum sends a retained coset
generator to the corresponding class of the native coinvariants. -/
def inductionCosetInverse : (InductionRightCosets N →₀ A) →ₗ[k] Representation.IndV N.subtype A.ρ :=
  Finsupp.lsum k (fun q => Representation.IndV.mk N.subtype A.ρ (inductionCosetRep N q))

@[simp]
theorem inductionCosetInverse_single (q : InductionRightCosets N) (a : A) :
    inductionCosetInverse N A (Finsupp.single q a) =
      Representation.IndV.mk N.subtype A.ρ (inductionCosetRep N q) a := by
  simp [inductionCosetInverse]

/-- Native coinvariants move a subgroup factor from the group
coordinate onto the coefficient. -/
theorem inductionMk_mul (s : N) (g : G) (a : A) :
    Representation.IndV.mk N.subtype A.ρ ((s : G) * g) a =
      Representation.IndV.mk N.subtype A.ρ g (A.ρ s⁻¹ a) := by
  simpa only [Representation.IndV.mk, LinearMap.coe_comp, Function.comp_apply,
    TensorProduct.mk_apply, MonoidHom.comp_apply, inv_inv,
    Subgroup.subtype_apply, Representation.ofMulAction_single, smul_eq_mul] using
    (Representation.Coinvariants.mk_inv_tmul
      ((Representation.leftRegular k G).comp N.subtype) A.ρ
      (MonoidAlgebra.single g 1) a s⁻¹)

theorem inductionCosetMap_left_inv :
    inductionCosetInverse N A ∘ₗ inductionCosetMap N A = LinearMap.id := by
  apply Representation.IndV.hom_ext
  intro g
  apply LinearMap.ext
  intro a
  change inductionCosetInverse N A (inductionCosetMap N A
    (Representation.IndV.mk N.subtype A.ρ g a)) = Representation.IndV.mk N.subtype A.ρ g a
  rw [inductionCosetMap_mk, inductionCosetInverse_single]
  simpa only [inductionCosetCoordinate_mul_rep] using
    (inductionMk_mul N A (inductionCosetCoordinate N g)
      (inductionCosetRep N (Quotient.mk (QuotientGroup.rightRel N) g)) a).symm

theorem inductionCosetMap_right_inv :
    inductionCosetMap N A ∘ₗ inductionCosetInverse N A = LinearMap.id := by
  apply Finsupp.lhom_ext'
  intro q
  apply LinearMap.ext
  intro a
  change inductionCosetMap N A (inductionCosetInverse N A (Finsupp.single q a)) =
    Finsupp.single q a
  rw [inductionCosetInverse_single, inductionCosetMap_mk]
  simp

/-- The underlying linear equivalence between Mathlib subgroup
induction and the direct sum over right cosets. -/
def inductionCosetEquiv :
    Representation.IndV N.subtype A.ρ ≃ₗ[k] (InductionRightCosets N →₀ A) :=
  LinearEquiv.ofLinearMap (inductionCosetMap N A) (inductionCosetInverse N A)
    (inductionCosetMap_right_inv N A) (inductionCosetMap_left_inv N A)

theorem inductionCosetMap_natural {B : Rep.{u} k N} (f : A ⟶ B) :
    inductionCosetMap N B ∘ₗ (Rep.indMap N.subtype f).hom.toLinearMap =
      Finsupp.mapRange.linearMap f.hom.toLinearMap ∘ₗ inductionCosetMap N A := by
  apply Representation.IndV.hom_ext
  intro g
  apply LinearMap.ext
  intro a
  have hgen : (Rep.indMap N.subtype f).hom
      (Representation.IndV.mk N.subtype A.ρ g a) =
        Representation.IndV.mk N.subtype B.ρ g (f.hom a) := by
    simp [Rep.indMap, Representation.IndV.mk]
  change inductionCosetMap N B ((Rep.indMap N.subtype f).hom
      (Representation.IndV.mk N.subtype A.ρ g a)) =
    Finsupp.mapRange.linearMap f.hom.toLinearMap (inductionCosetMap N A
      (Representation.IndV.mk N.subtype A.ρ g a))
  rw [hgen, inductionCosetMap_mk, inductionCosetMap_mk]
  simp [Rep.hom_comm_apply]

/-- Induction along an actual subgroup inclusion is exact on
monomorphisms, as the underlying module is a direct sum. -/
instance induction_subgroup_preservesMonos :
    (Rep.indFunctor.{u} k N.subtype).PreservesMonomorphisms where
  preserves {A B} f hf := by
    apply (Rep.mono_iff_injective (Rep.indMap N.subtype f)).2
    intro x y h
    have hnat := inductionCosetMap_natural N A f
    have hx := LinearMap.congr_fun hnat x
    have hy := LinearMap.congr_fun hnat y
    have heq : Finsupp.mapRange.linearMap f.hom.toLinearMap (inductionCosetMap N A x) =
        Finsupp.mapRange.linearMap f.hom.toLinearMap (inductionCosetMap N A y) := by
      exact hx.symm.trans ((congrArg (inductionCosetMap N B) h).trans hy)
    have hs : inductionCosetMap N A x = inductionCosetMap N A y := by
      ext q
      have hh := congrArg (fun v : InductionRightCosets N →₀ B => v q) heq
      apply (Rep.mono_iff_injective f).1 hf
      change f.hom.toLinearMap ((inductionCosetMap N A x) q) =
        f.hom.toLinearMap ((inductionCosetMap N A y) q)
      simpa only [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply] using hh
    exact (inductionCosetEquiv N A).injective hs

/-- Restriction of an injective representation to any subgroup
is again injective. -/
instance subgroupRestriction_preservesInjectives :
    (Rep.resFunctor.{u} (k := k) N.subtype).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (Rep.indResAdjunction.{u,u,u,u} k N.subtype)

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
