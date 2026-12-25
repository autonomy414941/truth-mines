/- SPDX-License-Identifier: MIT -/
module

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
abbrev absoluteBrauerUnitRep := factorRep K (SeparableClosure K)

/-- Give the separable-closure units their usual discrete topology. -/
abbrev absoluteBrauerUnitTop := discreteTopRep (absoluteBrauerUnitRep K)

/-- The ordinary Galois action on discrete units is genuinely
continuous for the Krull topology. -/
theorem absoluteBrauerUnit_action_continuous :
    Continuous (fun z : SepGal K × absoluteBrauerUnitTop K => (absoluteBrauerUnitTop K).ρ z.1 z.2) := by
  apply discreteTopRep_action_continuous
  intro a
  apply (IsLocallyConstant.iff_eventually_eq _).2
  intro g
  have ha : IsAlgebraic K a.toMul.val := Algebra.IsAlgebraic.isAlgebraic _
  filter_upwards [TruthMines.Core.NumberTheory.Transcendence.eventually_krull_apply_eq ha g] with h hh
  apply congrArg Additive.ofMul
  apply Units.ext
  exact hh

variable {K}
variable (N : OpenNormalSubgroup (SepGal K))

/-- The actual intermediate fixed field of an open normal subgroup. -/
abbrev absoluteFixedField : IntermediateField K (SeparableClosure K) :=
  IntermediateField.fixedField N.toSubgroup

/-- Its associated closed subgroup for the infinite Galois correspondence. -/
def absoluteClosedSubgroup : ClosedSubgroup (SepGal K) :=
  ⟨N.toSubgroup,N.toOpenSubgroup.isClosed⟩

instance : (absoluteClosedSubgroup N).Normal := by
  change N.toSubgroup.Normal
  infer_instance

theorem absoluteFixedField_fixingSubgroup :
    (absoluteFixedField N).fixingSubgroup = N.toSubgroup :=
  InfiniteGalois.fixingSubgroup_fixedField (absoluteClosedSubgroup N)

instance absoluteFixedField_finite : FiniteDimensional K (absoluteFixedField N) := by
  apply (InfiniteGalois.isOpen_iff_finite (absoluteFixedField N)).1
  rw [absoluteFixedField_fixingSubgroup]
  exact N.toOpenSubgroup.isOpen

/-- The genuine quotient-to-fixed-field Galois group isomorphism. -/
def absoluteQuotientEquiv : (SepGal K ⧸ N.toSubgroup) ≃* Gal(absoluteFixedField N/K) :=
  InfiniteGalois.normalAutEquivQuotient (absoluteClosedSubgroup N)

@[simp] theorem absoluteQuotientEquiv_apply (g : SepGal K) :
    absoluteQuotientEquiv N (openNormalProjection N g) =
      AlgEquiv.restrictNormalHom (absoluteFixedField N) g := rfl

/-- The finite-stage coefficient object is the genuine invariant
submodule of units, with its quotient-group action. -/
abbrev absoluteStageRep := finiteQuotientRep (absoluteBrauerUnitRep K) N

/-- Inclusion of fixed-field units into the actual invariant submodule. -/
def fixedUnitLinearMap : factorRep K (absoluteFixedField N) →ₗ[ULift.{u} ℤ] absoluteStageRep N := by
  let f : Additive (absoluteFixedField N)ˣ →+ Additive (SeparableClosure K)ˣ :=
    (Units.map (algebraMap (absoluteFixedField N) (SeparableClosure K)).toMonoidHom).toAdditive
  let into (a : factorRep K (absoluteFixedField N)) : absoluteStageRep N := ⟨f a,by
    intro g
    apply congrArg Additive.ofMul
    apply Units.ext
    change g.val a.toMul.val.val = a.toMul.val.val
    exact (IntermediateField.mem_fixedField_iff N.toSubgroup _).1 a.toMul.val.prop g.val g.prop⟩
  exact {
    toFun := into
    map_add' := by intro a b; apply Subtype.ext; exact map_add f a b
    map_smul' := by
      intro r a
      apply Subtype.ext
      change f (r.down • a) = r.down • f a
      exact map_zsmul f r.down a }

/-- The actual invariant unit group is canonically identified with
the multiplicative units of the fixed field. -/
def fixedUnitLinearEquiv : factorRep K (absoluteFixedField N) ≃ₗ[ULift.{u} ℤ] absoluteStageRep N := by
  refine LinearEquiv.ofBijective (fixedUnitLinearMap N) ⟨?_,?_⟩
  · intro a b h
    apply congrArg Additive.ofMul
    apply Units.ext
    apply Subtype.ext
    exact congrArg (fun x : absoluteStageRep N => x.val.toMul.val) h
  · intro x
    have hx (g : SepGal K) (hg : g ∈ N.toSubgroup) : g x.val.toMul.val = x.val.toMul.val := by
      exact congrArg (fun a : Additive (SeparableClosure K)ˣ => a.toMul.val) (x.prop ⟨g,hg⟩)
    let a : absoluteFixedField N := ⟨x.val.toMul.val,
      (IntermediateField.mem_fixedField_iff N.toSubgroup _).2 hx⟩
    have ha : a ≠ 0 := fun h => Units.ne_zero x.val.toMul (congrArg Subtype.val h)
    refine ⟨Additive.ofMul (Units.mk0 a ha),?_⟩
    apply Subtype.ext
    apply congrArg Additive.ofMul
    apply Units.ext
    rfl

theorem fixedUnitLinearEquiv_val (a : factorRep K (absoluteFixedField N)) :
    (fixedUnitLinearEquiv N a).val.toMul.val = a.toMul.val.val := rfl

/-- The coefficient identification intertwines the actual quotient
action and the actual fixed-field Galois action. -/
def fixedUnitRepMap :
    res (absoluteQuotientEquiv N).toMonoidHom (factorRep K (absoluteFixedField N)) ⟶ absoluteStageRep N := by
  refine Rep.ofHom ⟨(fixedUnitLinearEquiv N).toLinearMap,?_⟩
  intro q
  apply LinearMap.ext
  intro a
  induction q using QuotientGroup.induction_on with
  | H g =>
    apply Subtype.ext
    apply congrArg Additive.ofMul
    apply Units.ext
    change ((absoluteQuotientEquiv N) (openNormalProjection N g) a.toMul.val).val = g a.toMul.val.val
    rw [absoluteQuotientEquiv_apply]
    exact g.restrictNormal_commutes (absoluteFixedField N) a.toMul.val

theorem fixedUnitLinearEquiv_symm_val (a : absoluteStageRep N) :
    ((fixedUnitLinearEquiv N).symm a).toMul.val.val = a.val.toMul.val := by
  calc
    _ = (fixedUnitLinearEquiv N ((fixedUnitLinearEquiv N).symm a)).val.toMul.val :=
      (fixedUnitLinearEquiv_val N ((fixedUnitLinearEquiv N).symm a)).symm
    _ = _ := by rw [LinearEquiv.apply_symm_apply]

theorem fixedUnitLinearEquiv_symm_intertwines (q : SepGal K ⧸ N.toSubgroup) :
    (fixedUnitLinearEquiv N).symm.toLinearMap ∘ₗ (absoluteStageRep N).ρ q =
      (factorRep K (absoluteFixedField N)).ρ (absoluteQuotientEquiv N q) ∘ₗ
        (fixedUnitLinearEquiv N).symm.toLinearMap := by
  ext a
  apply (fixedUnitLinearEquiv N).injective
  change fixedUnitLinearEquiv N ((fixedUnitLinearEquiv N).symm ((absoluteStageRep N).ρ q a)) =
    fixedUnitLinearEquiv N ((factorRep K (absoluteFixedField N)).ρ (absoluteQuotientEquiv N q)
      ((fixedUnitLinearEquiv N).symm a))
  rw [LinearEquiv.apply_symm_apply]
  have h := LinearMap.congr_fun ((fixedUnitRepMap N).hom.isIntertwining' q) ((fixedUnitLinearEquiv N).symm a)
  change fixedUnitLinearEquiv N ((factorRep K (absoluteFixedField N)).ρ (absoluteQuotientEquiv N q)
    ((fixedUnitLinearEquiv N).symm a)) =
      (absoluteStageRep N).ρ q (fixedUnitLinearEquiv N ((fixedUnitLinearEquiv N).symm a)) at h
  rw [LinearEquiv.apply_symm_apply] at h
  exact h.symm

/-- The ordinary cohomology of a genuine finite quotient with its
invariant coefficients is the cohomology of the corresponding
finite Galois fixed field, via the existing native cohomology isomorphism. -/
def absoluteStageH2Iso : H2 (absoluteStageRep N) ≅ H2 (factorRep K (absoluteFixedField N)) :=
  groupCohomology.mapIso (absoluteQuotientEquiv N) (fixedUnitLinearEquiv N).symm
    (fixedUnitLinearEquiv_symm_intertwines N) 2

/-- The inverse coefficient map along the inverse quotient-to-field
group isomorphism. -/
def absoluteStageRepToField :
    res (absoluteQuotientEquiv N).symm.toMonoidHom (absoluteStageRep N) ⟶
      factorRep K (absoluteFixedField N) := by
  refine Rep.ofHom ⟨(fixedUnitLinearEquiv N).symm.toLinearMap,?_⟩
  intro g
  exact (fixedUnitLinearEquiv_symm_intertwines N ((absoluteQuotientEquiv N).symm g)).trans
    (by rw [MulEquiv.apply_symm_apply]; rfl)

/-- The actual cocycle map underlying the finite-stage comparison. -/
def absoluteStageToFieldCocycle (z : cocycles₂ (absoluteStageRep N)) : FactorSet K (absoluteFixedField N) :=
  mapCocycles₂ (absoluteQuotientEquiv N).symm.toMonoidHom (absoluteStageRepToField N) z

@[simp] theorem absoluteStageToFieldCocycle_apply (z : cocycles₂ (absoluteStageRep N))
    (g h : Gal(absoluteFixedField N/K)) :
    absoluteStageToFieldCocycle N z (g,h) =
      (fixedUnitLinearEquiv N).symm (z ((absoluteQuotientEquiv N).symm g,(absoluteQuotientEquiv N).symm h)) := rfl

theorem absoluteStageH2Iso_π (z : cocycles₂ (absoluteStageRep N)) :
    (absoluteStageH2Iso N).hom (H2π (absoluteStageRep N) z) =
      H2π (factorRep K (absoluteFixedField N)) (absoluteStageToFieldCocycle N z) := by
  change groupCohomology.map (absoluteQuotientEquiv N).symm.toMonoidHom (absoluteStageRepToField N) 2
    (H2π (absoluteStageRep N) z) = _
  exact H2π_comp_map_apply (absoluteQuotientEquiv N).symm.toMonoidHom (absoluteStageRepToField N) z


end TruthMines.Core.Algebra.BrauerGroup
