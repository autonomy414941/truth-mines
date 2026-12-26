/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.BrauerGroup.GaloisUnitStages

public import TruthMines.Core.Algebra.CentralSimple.CrossedProductInflation
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ProfiniteCohomologyDirectLimit
public import TruthMines.Core.NumberTheory.Arith.Galois
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.IsSepClosed

/-!
# The actual absolute field-unit stages

For the genuine absolute Galois group of the separable closure,
open normal subgroups correspond to finite Galois fixed fields.
Invariant units are the units of the actual fixed field, and the
quotient action is the actual Galois action. The coefficient ring is
the same universe-lifted integer ring used by the crossed products.
-/

@[expose] public noncomputable section

open CategoryTheory Rep groupCohomology TopRep ContRepresentation
open TruthMines.Core.Algebra.CentralSimple.CrossedProduct
open TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology
open IntermediateField

namespace TruthMines.Core.Algebra.BrauerGroup

universe u
variable (K : Type u) [Field K]

/-- The actual absolute Galois group of the separable closure. -/
abbrev SepGal := Gal(SeparableClosure K/K)

/-- The true absolute field-unit representation (multiplicative
units written additively). -/
abbrev absoluteBrauerUnitRep :=
  galoisBrauerUnitRep K (SeparableClosure K)

/-- Give the separable-closure units their usual discrete topology. -/
abbrev absoluteBrauerUnitTop :=
  galoisBrauerUnitTop K (SeparableClosure K)

/-- The ordinary Galois action on discrete units is genuinely
continuous for the Krull topology. -/
theorem absoluteBrauerUnit_action_continuous :
    Continuous (fun z : SepGal K × absoluteBrauerUnitTop K => (absoluteBrauerUnitTop K).ρ z.1 z.2) :=
  galoisBrauerUnit_action_continuous K (SeparableClosure K)

variable {K}
variable (N : OpenNormalSubgroup (SepGal K))

/-- The actual intermediate fixed field of an open normal subgroup. -/
abbrev absoluteFixedField : IntermediateField K (SeparableClosure K) :=
  galoisFixedField N

/-- Its associated closed subgroup for the infinite Galois correspondence. -/
abbrev absoluteClosedSubgroup : ClosedSubgroup (SepGal K) :=
  galoisClosedSubgroup N

theorem absoluteFixedField_fixingSubgroup :
    (absoluteFixedField N).fixingSubgroup = N.toSubgroup :=
  galoisFixedField_fixingSubgroup N

theorem absoluteFixedField_finite : FiniteDimensional K (absoluteFixedField N) :=
  galoisFixedField_finite N

/-- The genuine quotient-to-fixed-field Galois group isomorphism. -/
abbrev absoluteQuotientEquiv : (SepGal K ⧸ N.toSubgroup) ≃* Gal(absoluteFixedField N/K) :=
  galoisQuotientEquiv N

@[simp] theorem absoluteQuotientEquiv_apply (g : SepGal K) :
    absoluteQuotientEquiv N (openNormalProjection N g) =
      AlgEquiv.restrictNormalHom (absoluteFixedField N) g :=
  galoisQuotientEquiv_apply N g

/-- The finite-stage coefficient object is the genuine invariant
submodule of units, with its quotient-group action. -/
abbrev absoluteStageRep :=
  galoisStageRep N

/-- Inclusion of fixed-field units into the actual invariant submodule. -/
abbrev fixedUnitLinearMap : factorRep K (absoluteFixedField N) →ₗ[ULift.{u} ℤ] absoluteStageRep N :=
  galoisFixedUnitLinearMap N

/-- The actual invariant unit group is canonically identified with
the multiplicative units of the fixed field. -/
abbrev fixedUnitLinearEquiv : factorRep K (absoluteFixedField N) ≃ₗ[ULift.{u} ℤ] absoluteStageRep N :=
  galoisFixedUnitLinearEquiv N

theorem fixedUnitLinearEquiv_val (a : factorRep K (absoluteFixedField N)) :
    (fixedUnitLinearEquiv N a).val.toMul.val = a.toMul.val.val :=
  galoisFixedUnitLinearEquiv_val N a

/-- The coefficient identification intertwines the actual quotient
action and the actual fixed-field Galois action. -/
abbrev fixedUnitRepMap :
    res (absoluteQuotientEquiv N).toMonoidHom (factorRep K (absoluteFixedField N)) ⟶ absoluteStageRep N :=
  galoisFixedUnitRepMap N

theorem fixedUnitLinearEquiv_symm_val (a : absoluteStageRep N) :
    ((fixedUnitLinearEquiv N).symm a).toMul.val.val = a.val.toMul.val :=
  galoisFixedUnitLinearEquiv_symm_val N a

theorem fixedUnitLinearEquiv_symm_intertwines (q : SepGal K ⧸ N.toSubgroup) :
    (fixedUnitLinearEquiv N).symm.toLinearMap ∘ₗ (absoluteStageRep N).ρ q =
      (factorRep K (absoluteFixedField N)).ρ (absoluteQuotientEquiv N q) ∘ₗ
        (fixedUnitLinearEquiv N).symm.toLinearMap :=
  galoisFixedUnitLinearEquiv_symm_intertwines N q

/-- The ordinary cohomology of a genuine finite quotient with its
invariant coefficients is the cohomology of the corresponding
finite Galois fixed field, via the existing native cohomology isomorphism. -/
abbrev absoluteStageH2Iso : H2 (absoluteStageRep N) ≅ H2 (factorRep K (absoluteFixedField N)) :=
  galoisStageH2Iso N

/-- The inverse coefficient map along the inverse quotient-to-field
group isomorphism. -/
abbrev absoluteStageRepToField :
    res (absoluteQuotientEquiv N).symm.toMonoidHom (absoluteStageRep N) ⟶
      factorRep K (absoluteFixedField N) :=
  galoisStageRepToField N

/-- The actual cocycle map underlying the finite-stage comparison. -/
abbrev absoluteStageToFieldCocycle (z : cocycles₂ (absoluteStageRep N)) : FactorSet K (absoluteFixedField N) :=
  galoisStageToFieldCocycle N z

@[simp] theorem absoluteStageToFieldCocycle_apply (z : cocycles₂ (absoluteStageRep N))
    (g h : Gal(absoluteFixedField N/K)) :
    absoluteStageToFieldCocycle N z (g,h) =
      (fixedUnitLinearEquiv N).symm (z ((absoluteQuotientEquiv N).symm g,(absoluteQuotientEquiv N).symm h)) :=
  galoisStageToFieldCocycle_apply N z g h

theorem absoluteStageH2Iso_π (z : cocycles₂ (absoluteStageRep N)) :
    (absoluteStageH2Iso N).hom (H2π (absoluteStageRep N) z) =
      H2π (factorRep K (absoluteFixedField N)) (absoluteStageToFieldCocycle N z) :=
  galoisStageH2Iso_π N z

end TruthMines.Core.Algebra.BrauerGroup
