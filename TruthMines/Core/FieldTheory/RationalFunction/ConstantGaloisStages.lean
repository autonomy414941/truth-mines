/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.FieldTheory.RationalFunction.ConstantGalois
public import TruthMines.Core.Algebra.BrauerGroup.GaloisUnitStages

/-! The finite Galois stages of a Galois constant extension commute
with adjoining the rational indeterminate: the fixed field of the
corresponding open normal subgroup is exactly its rational function
field. -/

@[expose] public noncomputable section

open CategoryTheory IntermediateField
open scoped RatFunc
open TruthMines.Core.Algebra.BrauerGroup

namespace TruthMines.Core.FieldTheory.RationalFunction

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
universe u

variable {K L : Type u} [Field K] [Field L] [Algebra K L] [IsGalois K L]
attribute [local instance] Polynomial.algebra
local instance : IsGalois (RatFunc K) (RatFunc L) := constant_isGalois

local notation "Γ" => (Gal(L/K))
local notation "Γt" => (Gal(RatFunc L/RatFunc K))
local notation "e" => (constantGaloisHomeomorph (K := K) (L := L))

/-- Transport an actual open normal subgroup under the true constant
Galois group equivalence. -/
def constantStage (N : OpenNormalSubgroup Γ) : OpenNormalSubgroup Γt where
  toOpenSubgroup := OpenSubgroup.comap (e).symm.toMonoidHom (e).symm.continuous_toFun N.toOpenSubgroup
  isNormal' := Subgroup.Normal.comap (inferInstance : N.toSubgroup.Normal) (e).symm.toMonoidHom

@[simp] theorem mem_constantStage (N : OpenNormalSubgroup Γ) (g : Γt) :
    g ∈ constantStage N ↔ (e).symm g ∈ N := Iff.rfl

variable (E : IntermediateField K L)

/-- The actual rational function field of an intermediate constant
field embeds in the larger rational function field over the base. -/
def intermediateRationalMap : RatFunc E →ₐ[RatFunc K] RatFunc L where
  __ := coefficientMap (algebraMap E L)
  commutes' x := by
    change coefficientMap (algebraMap E L) (algebraMap (RatFunc K) (RatFunc E) x) =
      algebraMap (RatFunc K) (RatFunc L) x
    rw [constant_algebraMap_eq, constant_algebraMap_eq, ← RingHom.comp_apply,
      ← coefficientMap_comp, ← IsScalarTower.algebraMap_eq K E L]

/-- The actual image intermediate field. -/
abbrev intermediateRationalField : IntermediateField (RatFunc K) (RatFunc L) :=
  (intermediateRationalMap E).fieldRange

private theorem constantAut_coeff_apply (g : Γ) (p : RatFunc E)
    (hg : g ∈ E.fixingSubgroup) :
    extendConstantAut g (intermediateRationalMap E p) = intermediateRationalMap E p := by
  change coefficientMap g.toRingEquiv.toRingHom (coefficientMap (algebraMap E L) p) =
    coefficientMap (algebraMap E L) p
  rw [← RingHom.comp_apply, ← coefficientMap_comp]
  have h : g.toRingEquiv.toRingHom.comp (algebraMap E L) = algebraMap E L :=
    RingHom.ext fun x => (E.mem_fixingSubgroup_iff g).mp hg x x.prop
  rw [h]

/-- Fixing the actual rational function field of a constant stage is
equivalent to fixing the constant stage itself. -/
theorem constantAut_fixingSubgroup (g : Γt) :
    g ∈ (intermediateRationalField E).fixingSubgroup ↔ (e).symm g ∈ E.fixingSubgroup := by
  constructor
  · intro hg
    apply (E.mem_fixingSubgroup_iff _).2
    intro x hx
    have hm : algebraMap L (RatFunc L) x ∈ intermediateRationalField E :=
      ⟨algebraMap E (RatFunc E) ⟨x,hx⟩, coefficientMap_const _ _⟩
    have hh := ((intermediateRationalField E).mem_fixingSubgroup_iff _).1 hg _ hm
    apply (algebraMap L (RatFunc L)).injective
    have h := restrictConstantAut_apply g x
    change algebraMap L (RatFunc L) ((e).symm g x) = g (algebraMap L (RatFunc L) x) at h
    exact h.trans hh
  · intro hg
    apply ((intermediateRationalField E).mem_fixingSubgroup_iff _).2
    rintro _ ⟨p,rfl⟩
    have hh : extendConstantAut ((e).symm g) = g := (e).apply_symm_apply g
    rw [← hh]
    exact constantAut_coeff_apply E ((e).symm g) p hg

/-- The rational function field of the native fixed field is exactly
the native fixed field in the transported rational extension. -/
theorem constantStage_fixedField (N : OpenNormalSubgroup Γ) :
    intermediateRationalField (galoisFixedField N) = galoisFixedField (constantStage N) := by
  have h : (intermediateRationalField (galoisFixedField N)).fixingSubgroup =
      (constantStage N).toSubgroup := by
    ext g
    rw [constantAut_fixingSubgroup, galoisFixedField_fixingSubgroup]
    rfl
  rw [← InfiniteGalois.fixedField_fixingSubgroup (intermediateRationalField (galoisFixedField N)), h]

/-- The actual finite stage field equivalence respecting its embedding
in the rational function field. -/
def constantStageFieldEquiv (N : OpenNormalSubgroup Γ) :
    RatFunc (galoisFixedField N) ≃ₐ[RatFunc K] galoisFixedField (constantStage N) :=
  (intermediateRationalMap (galoisFixedField N)).equivFieldRange.trans
    (IntermediateField.equivOfEq (constantStage_fixedField N))

@[simp] theorem constantStageFieldEquiv_val (N : OpenNormalSubgroup Γ)
    (x : RatFunc (galoisFixedField N)) :
    (constantStageFieldEquiv N x).val = intermediateRationalMap (galoisFixedField N) x := rfl

end TruthMines.Core.FieldTheory.RationalFunction
