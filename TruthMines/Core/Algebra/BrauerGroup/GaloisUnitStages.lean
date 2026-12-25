/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.CentralSimple.CrossedProductInflation
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ProfiniteCohomologyDirectLimit
public import TruthMines.Core.NumberTheory.Arith.Galois
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.IsSepClosed

/-!
# The actual Galois field-unit stages

For an arbitrary Galois field extension, finite or infinite,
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
variable (K L : Type u) [Field K] [Field L] [Algebra K L] [IsGalois K L]

/-- The actual Galois group of the extension. -/
abbrev GaloisGroupOf := Gal(L/K)

/-- The true Galois field-unit representation (multiplicative
units written additively). -/
abbrev galoisBrauerUnitRep := factorRep K (L)

/-- Give the extension field units their usual discrete topology. -/
abbrev galoisBrauerUnitTop := discreteTopRep (galoisBrauerUnitRep K L)

/-- The ordinary Galois action on discrete units is genuinely
continuous for the Krull topology. -/
theorem galoisBrauerUnit_action_continuous :
    Continuous (fun z : GaloisGroupOf K L × galoisBrauerUnitTop K L => (galoisBrauerUnitTop K L).ρ z.1 z.2) := by
  apply discreteTopRep_action_continuous
  intro a
  apply (IsLocallyConstant.iff_eventually_eq _).2
  intro g
  have ha : IsAlgebraic K a.toMul.val := Algebra.IsAlgebraic.isAlgebraic _
  filter_upwards [TruthMines.Core.NumberTheory.Transcendence.eventually_krull_apply_eq ha g] with h hh
  apply congrArg Additive.ofMul
  apply Units.ext
  exact hh

variable {K L}
variable (N : OpenNormalSubgroup (GaloisGroupOf K L))

/-- The actual intermediate fixed field of an open normal subgroup. -/
abbrev galoisFixedField : IntermediateField K (L) :=
  IntermediateField.fixedField N.toSubgroup

/-- Its associated closed subgroup for the infinite Galois correspondence. -/
def galoisClosedSubgroup : ClosedSubgroup (GaloisGroupOf K L) :=
  ⟨N.toSubgroup,N.toOpenSubgroup.isClosed⟩

instance : (galoisClosedSubgroup N).Normal := by
  change N.toSubgroup.Normal
  infer_instance

theorem galoisFixedField_fixingSubgroup :
    (galoisFixedField N).fixingSubgroup = N.toSubgroup :=
  InfiniteGalois.fixingSubgroup_fixedField (galoisClosedSubgroup N)

instance galoisFixedField_finite : FiniteDimensional K (galoisFixedField N) := by
  apply (InfiniteGalois.isOpen_iff_finite (galoisFixedField N)).1
  rw [galoisFixedField_fixingSubgroup]
  exact N.toOpenSubgroup.isOpen

/-- The genuine quotient-to-fixed-field Galois group isomorphism. -/
def galoisQuotientEquiv : (GaloisGroupOf K L ⧸ N.toSubgroup) ≃* Gal(galoisFixedField N/K) :=
  InfiniteGalois.normalAutEquivQuotient (galoisClosedSubgroup N)

@[simp] theorem galoisQuotientEquiv_apply (g : GaloisGroupOf K L) :
    galoisQuotientEquiv N (openNormalProjection N g) =
      AlgEquiv.restrictNormalHom (galoisFixedField N) g := rfl

/-- The finite-stage coefficient object is the genuine invariant
submodule of units, with its quotient-group action. -/
abbrev galoisStageRep := finiteQuotientRep (galoisBrauerUnitRep K L) N

/-- Inclusion of fixed-field units into the actual invariant submodule. -/
def galoisFixedUnitLinearMap : factorRep K (galoisFixedField N) →ₗ[ULift.{u} ℤ] galoisStageRep N := by
  let f : Additive (galoisFixedField N)ˣ →+ Additive (L)ˣ :=
    (Units.map (algebraMap (galoisFixedField N) (L)).toMonoidHom).toAdditive
  let into (a : factorRep K (galoisFixedField N)) : galoisStageRep N := ⟨f a,by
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
def galoisFixedUnitLinearEquiv : factorRep K (galoisFixedField N) ≃ₗ[ULift.{u} ℤ] galoisStageRep N := by
  refine LinearEquiv.ofBijective (galoisFixedUnitLinearMap N) ⟨?_,?_⟩
  · intro a b h
    apply congrArg Additive.ofMul
    apply Units.ext
    apply Subtype.ext
    exact congrArg (fun x : galoisStageRep N => x.val.toMul.val) h
  · intro x
    have hx (g : GaloisGroupOf K L) (hg : g ∈ N.toSubgroup) : g x.val.toMul.val = x.val.toMul.val := by
      exact congrArg (fun a : Additive (L)ˣ => a.toMul.val) (x.prop ⟨g,hg⟩)
    let a : galoisFixedField N := ⟨x.val.toMul.val,
      (IntermediateField.mem_fixedField_iff N.toSubgroup _).2 hx⟩
    have ha : a ≠ 0 := fun h => Units.ne_zero x.val.toMul (congrArg Subtype.val h)
    refine ⟨Additive.ofMul (Units.mk0 a ha),?_⟩
    apply Subtype.ext
    apply congrArg Additive.ofMul
    apply Units.ext
    rfl

theorem galoisFixedUnitLinearEquiv_val (a : factorRep K (galoisFixedField N)) :
    (galoisFixedUnitLinearEquiv N a).val.toMul.val = a.toMul.val.val := rfl

/-- The coefficient identification intertwines the actual quotient
action and the actual fixed-field Galois action. -/
def galoisFixedUnitRepMap :
    res (galoisQuotientEquiv N).toMonoidHom (factorRep K (galoisFixedField N)) ⟶ galoisStageRep N := by
  refine Rep.ofHom ⟨(galoisFixedUnitLinearEquiv N).toLinearMap,?_⟩
  intro q
  apply LinearMap.ext
  intro a
  induction q using QuotientGroup.induction_on with
  | H g =>
    apply Subtype.ext
    apply congrArg Additive.ofMul
    apply Units.ext
    change ((galoisQuotientEquiv N) (openNormalProjection N g) a.toMul.val).val = g a.toMul.val.val
    rw [galoisQuotientEquiv_apply]
    exact g.restrictNormal_commutes (galoisFixedField N) a.toMul.val

theorem galoisFixedUnitLinearEquiv_symm_val (a : galoisStageRep N) :
    ((galoisFixedUnitLinearEquiv N).symm a).toMul.val.val = a.val.toMul.val := by
  calc
    _ = (galoisFixedUnitLinearEquiv N ((galoisFixedUnitLinearEquiv N).symm a)).val.toMul.val :=
      (galoisFixedUnitLinearEquiv_val N ((galoisFixedUnitLinearEquiv N).symm a)).symm
    _ = _ := by rw [LinearEquiv.apply_symm_apply]

theorem galoisFixedUnitLinearEquiv_symm_intertwines (q : GaloisGroupOf K L ⧸ N.toSubgroup) :
    (galoisFixedUnitLinearEquiv N).symm.toLinearMap ∘ₗ (galoisStageRep N).ρ q =
      (factorRep K (galoisFixedField N)).ρ (galoisQuotientEquiv N q) ∘ₗ
        (galoisFixedUnitLinearEquiv N).symm.toLinearMap := by
  ext a
  apply (galoisFixedUnitLinearEquiv N).injective
  change galoisFixedUnitLinearEquiv N ((galoisFixedUnitLinearEquiv N).symm ((galoisStageRep N).ρ q a)) =
    galoisFixedUnitLinearEquiv N ((factorRep K (galoisFixedField N)).ρ (galoisQuotientEquiv N q)
      ((galoisFixedUnitLinearEquiv N).symm a))
  rw [LinearEquiv.apply_symm_apply]
  have h := LinearMap.congr_fun ((galoisFixedUnitRepMap N).hom.isIntertwining' q) ((galoisFixedUnitLinearEquiv N).symm a)
  change galoisFixedUnitLinearEquiv N ((factorRep K (galoisFixedField N)).ρ (galoisQuotientEquiv N q)
    ((galoisFixedUnitLinearEquiv N).symm a)) =
      (galoisStageRep N).ρ q (galoisFixedUnitLinearEquiv N ((galoisFixedUnitLinearEquiv N).symm a)) at h
  rw [LinearEquiv.apply_symm_apply] at h
  exact h.symm

/-- The ordinary cohomology of a genuine finite quotient with its
invariant coefficients is the cohomology of the corresponding
finite Galois fixed field, via the existing native cohomology isomorphism. -/
def galoisStageH2Iso : H2 (galoisStageRep N) ≅ H2 (factorRep K (galoisFixedField N)) :=
  groupCohomology.mapIso (galoisQuotientEquiv N) (galoisFixedUnitLinearEquiv N).symm
    (galoisFixedUnitLinearEquiv_symm_intertwines N) 2

/-- The inverse coefficient map along the inverse quotient-to-field
group isomorphism. -/
def galoisStageRepToField :
    res (galoisQuotientEquiv N).symm.toMonoidHom (galoisStageRep N) ⟶
      factorRep K (galoisFixedField N) := by
  refine Rep.ofHom ⟨(galoisFixedUnitLinearEquiv N).symm.toLinearMap,?_⟩
  intro g
  exact (galoisFixedUnitLinearEquiv_symm_intertwines N ((galoisQuotientEquiv N).symm g)).trans
    (by rw [MulEquiv.apply_symm_apply]; rfl)

/-- The actual cocycle map underlying the finite-stage comparison. -/
def galoisStageToFieldCocycle (z : cocycles₂ (galoisStageRep N)) : FactorSet K (galoisFixedField N) :=
  mapCocycles₂ (galoisQuotientEquiv N).symm.toMonoidHom (galoisStageRepToField N) z

@[simp] theorem galoisStageToFieldCocycle_apply (z : cocycles₂ (galoisStageRep N))
    (g h : Gal(galoisFixedField N/K)) :
    galoisStageToFieldCocycle N z (g,h) =
      (galoisFixedUnitLinearEquiv N).symm (z ((galoisQuotientEquiv N).symm g,(galoisQuotientEquiv N).symm h)) := rfl

theorem galoisStageH2Iso_π (z : cocycles₂ (galoisStageRep N)) :
    (galoisStageH2Iso N).hom (H2π (galoisStageRep N) z) =
      H2π (factorRep K (galoisFixedField N)) (galoisStageToFieldCocycle N z) := by
  change groupCohomology.map (galoisQuotientEquiv N).symm.toMonoidHom (galoisStageRepToField N) 2
    (H2π (galoisStageRep N) z) = _
  exact H2π_comp_map_apply (galoisQuotientEquiv N).symm.toMonoidHom (galoisStageRepToField N) z


end TruthMines.Core.Algebra.BrauerGroup
