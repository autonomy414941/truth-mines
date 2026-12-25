/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.FieldTheory.RationalFunction.ConstantGaloisStages
public import TruthMines.Core.Algebra.CentralSimple.CrossedProductDegreeBaseChange
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.DiscreteGroupCohomology

/-! Actual finite-stage coefficient and group maps for scalar extension
to a rational function field. -/

@[expose] public noncomputable section

open CategoryTheory IntermediateField Rep groupCohomology
open scoped RatFunc
open TruthMines.Core.Algebra.BrauerGroup
open TruthMines.Core.Algebra.CentralSimple.CrossedProduct
open TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

namespace TruthMines.Core.FieldTheory.RationalFunction

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 400000
universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L] [IsGalois K L]
attribute [local instance] Polynomial.algebra
local instance : IsGalois (RatFunc K) (RatFunc L) := constant_isGalois
local notation "Γ" => (Gal(L/K))
local notation "Γt" => (Gal(RatFunc L/RatFunc K))
local notation "e" => (constantGaloisHomeomorph (K := K) (L := L))

variable (N : OpenNormalSubgroup (Gal(L/K)))
include N
local notation "Nt" => (constantStage (K := K) (L := L) N)
local notation "Ks" => (galoisFixedField (K := K) (L := L) N)
local notation "Kt" => (galoisFixedField (K := RatFunc K) (L := RatFunc L) Nt)

/-- The actual finite quotient equivalence induced by constant extension. -/
def constantQuotientEquiv (U : OpenNormalSubgroup (Gal(L/K))) :
    (Gal(L/K) ⧸ (U.toSubgroup : Subgroup (Gal(L/K)))) ≃*
      (Gal(RatFunc L/RatFunc K) ⧸ ((constantStage U).toSubgroup : Subgroup (Gal(RatFunc L/RatFunc K)))) :=
  QuotientGroup.congr U.toSubgroup (constantStage U).toSubgroup (e).toMulEquiv (by
    ext g
    constructor
    · rintro ⟨h,hh,rfl⟩
      change e h ∈ constantStage U
      rw [mem_constantStage,(e).symm_apply_apply]
      exact hh
    · intro hg
      exact ⟨(e).symm g, (mem_constantStage U g).1 hg, (e).apply_symm_apply g⟩)

@[simp] theorem constantQuotientEquiv_projection (g : Γ) :
    constantQuotientEquiv N (openNormalProjection N g) =
      openNormalProjection Nt (e g) := rfl

/-- The actual finite Galois groups of the fixed-field stages. -/
def constantStageAutEquiv (U : OpenNormalSubgroup (Gal(L/K))) :
    Gal((galoisFixedField U)/K) ≃* Gal((galoisFixedField (constantStage U))/RatFunc K) :=
  (galoisQuotientEquiv U).symm.trans ((constantQuotientEquiv U).trans (galoisQuotientEquiv (constantStage U)))

theorem constantStageAutEquiv_quotient (q : Γ ⧸ (N.toSubgroup : Subgroup Γ)) :
    constantStageAutEquiv N (galoisQuotientEquiv N q) =
      galoisQuotientEquiv Nt (constantQuotientEquiv N q) := by
  change galoisQuotientEquiv Nt (constantQuotientEquiv N
    ((galoisQuotientEquiv N).symm (galoisQuotientEquiv N q))) = _
  rw [MulEquiv.symm_apply_apply]

/-- The actual finite-stage constant embedding into the transported
fixed field. -/
def constantStageCoeffAlgHom : Ks →ₐ[K] Kt where
  toFun x := ⟨algebraMap L (RatFunc L) x.val, by
    apply (IntermediateField.mem_fixedField_iff _ _).2
    intro g hg
    have h : (e).symm g ∈ N := (mem_constantStage N g).1 hg
    have hf := (IntermediateField.mem_fixedField_iff _ _).1 x.prop ((e).symm g) h
    have he : g = extendConstantAut ((e).symm g) := ((e).apply_symm_apply g).symm
    rw [he, extendConstantAut_const,hf]⟩
  map_zero' := Subtype.ext (map_zero _)
  map_one' := Subtype.ext (map_one _)
  map_add' x y := Subtype.ext (map_add _ x.val y.val)
  map_mul' x y := Subtype.ext (map_mul _ x.val y.val)
  commutes' x := Subtype.ext (by
    change algebraMap L (RatFunc L) (algebraMap K L x) = _
    rw [← IsScalarTower.algebraMap_apply]
    rfl)

@[simp] theorem constantStageCoeffAlgHom_val (x : Ks) :
    (constantStageCoeffAlgHom N x).val = algebraMap L (RatFunc L) x.val := rfl

/-- The finite-stage coefficient embedding is equivariant under the
actual finite Galois group equivalence. -/
theorem constantStageCoeffAlgHom_equivariant (g : Gal(Ks/K)) (x : Ks) :
    constantStageAutEquiv N g (constantStageCoeffAlgHom N x) =
      constantStageCoeffAlgHom N (g x) := by
  obtain ⟨q,rfl⟩ := (galoisQuotientEquiv (K := K) (L := L) N).surjective g
  induction q using QuotientGroup.induction_on with
  | H h =>
    rw [constantStageAutEquiv_quotient]
    change galoisQuotientEquiv Nt (constantQuotientEquiv N (openNormalProjection N h))
      (constantStageCoeffAlgHom N x) =
        constantStageCoeffAlgHom N ((galoisQuotientEquiv N (openNormalProjection N h)) x)
    rw [constantQuotientEquiv_projection, galoisQuotientEquiv_apply, galoisQuotientEquiv_apply]
    apply Subtype.ext
    calc
      _ = (e h) ((constantStageCoeffAlgHom N x).val) :=
        AlgEquiv.restrictNormal_apply Kt (e h) _
      _ = algebraMap L (RatFunc L) (h x.val) := extendConstantAut_const h x.val
      _ = _ := congrArg (algebraMap L (RatFunc L)) (AlgEquiv.restrictNormal_apply Ks h x).symm

omit N in
theorem constantStage_degree (U : OpenNormalSubgroup (Gal(L/K))) :
    Module.finrank K (galoisFixedField U) =
      Module.finrank (RatFunc K) (galoisFixedField (constantStage U)) := by
  rw [← IsGalois.card_aut_eq_finrank (F := K) (E := galoisFixedField U),
    ← IsGalois.card_aut_eq_finrank (F := RatFunc K) (E := galoisFixedField (constantStage U))]
  exact Nat.card_congr (constantStageAutEquiv U).toEquiv

/-- The coefficient map on actual open-normal quotient stages. -/
def constantQuotientCoeffMap :
    Rep.res (constantQuotientEquiv N).symm.toMonoidHom (galoisStageRep (K := K) (L := L) N) ⟶
      galoisStageRep (K := RatFunc K) (L := RatFunc L) Nt := by
  let f : Additive Lˣ →+ Additive (RatFunc L)ˣ :=
    (Units.map (algebraMap L (RatFunc L)).toMonoidHom).toAdditive
  let into (a : galoisStageRep N) : galoisStageRep Nt := ⟨f a.val,by
    intro g
    apply congrArg Additive.ofMul
    apply Units.ext
    have hg : (e).symm g.val ∈ N := (mem_constantStage N g.val).1 g.prop
    have h := congrArg (fun u : Additive Lˣ => u.toMul.val) (a.prop ⟨(e).symm g.val,hg⟩)
    change (e).symm g.val a.val.toMul.val = a.val.toMul.val at h
    change g.val (algebraMap L (RatFunc L) a.val.toMul.val) = algebraMap L (RatFunc L) a.val.toMul.val
    exact (restrictConstantAut_apply g.val a.val.toMul.val).symm.trans
      (congrArg (algebraMap L (RatFunc L)) h)⟩
  refine Rep.ofHom {
    toLinearMap := {
      toFun := into
      map_add' := fun a b => Subtype.ext (map_add f a.val b.val)
      map_smul' := fun r a => Subtype.ext (f.map_zsmul r.down a.val) }
    isIntertwining' := ?_ }
  intro q
  apply LinearMap.ext
  intro a
  induction q using QuotientGroup.induction_on with
  | H g =>
    have hq : (constantQuotientEquiv N).symm (openNormalProjection Nt g) =
        openNormalProjection N ((e).symm g) := by
      apply (constantQuotientEquiv N).injective
      rw [MulEquiv.apply_symm_apply,constantQuotientEquiv_projection,(e).apply_symm_apply]
    change into ((galoisStageRep N).ρ ((constantQuotientEquiv N).symm (openNormalProjection Nt g)) a) =
      (galoisStageRep Nt).ρ (openNormalProjection Nt g) (into a)
    rw [hq]
    apply Subtype.ext
    apply congrArg Additive.ofMul
    apply Units.ext
    change algebraMap L (RatFunc L) ((e).symm g a.val.toMul.val) = g (algebraMap L (RatFunc L) a.val.toMul.val)
    exact restrictConstantAut_apply g a.val.toMul.val

@[simp] theorem constantQuotientCoeffMap_value (a : galoisStageRep N) :
    ((constantQuotientCoeffMap N).hom a).val.toMul.val = algebraMap L (RatFunc L) a.val.toMul.val := rfl

end TruthMines.Core.FieldTheory.RationalFunction
