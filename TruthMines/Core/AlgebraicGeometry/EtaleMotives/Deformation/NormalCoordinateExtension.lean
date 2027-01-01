/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.NormalCoordinates
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.NormalCoordinateQuotient
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.NormalRegularStep

/-! # Extension of normal coordinates along a regular sequence -/

open scoped Polynomial
@[expose] public noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
universe u
variable {R : Type u} [CommRing R] (J : Ideal R) (x : R)
local notation "K" => (J ⊔ Ideal.span (singleton x : Set R))
local notation "rJ" => Ideal.Quotient.mk J
local notation "rK" => Ideal.Quotient.mk K
local notation "a" => algebraMap R (normalRing J) x
local notation "inc" => extendedReesIncl (le_sup_left : J ≤ K)

def stepCenterEquiv : scalarQuot (rJ x) ≃+* R ⧸ K :=
  (Ideal.quotEquivOfEq (show Ideal.span (singleton (rJ x) : Set (R ⧸ J)) =
      (Ideal.span (singleton x : Set R)).map rJ by rw [Ideal.map_span,Set.image_singleton])).trans
    (DoubleQuot.quotQuotEquivQuotSup J (Ideal.span (singleton x : Set R)))

theorem stepCenterEquiv_symm_mk (r : R) :
    (stepCenterEquiv J x).symm (rK r) = scalarRed (rJ x) (rJ r) := by
  apply (stepCenterEquiv J x).injective
  rw [RingEquiv.apply_symm_apply]
  rfl

variable {n : ℕ} (c : NormalCoordinates J n)

theorem center_eq : c.equiv (MvPolynomial.C (rJ x)) = a :=
  c.map_C _

def oldVariablesOverNewCenter :
    MvPolynomial (Fin n) (R ⧸ K) ≃+* scalarQuot a :=
  (MvPolynomial.mapEquiv _ (stepCenterEquiv J x).symm).trans
    ((coordinateQuotEquiv (rJ x) c.equiv).trans
      (Ideal.quotEquivOfEq (congrArg (fun s : normalRing J ↦ Ideal.span (singleton s : Set _)) (center_eq J x c))))

theorem oldVariablesOverNewCenter_C (r : R) :
    oldVariablesOverNewCenter J x c (MvPolynomial.C (rK r)) =
      scalarRed a (normalOverCenter J (rJ r)) := by
  unfold oldVariablesOverNewCenter
  simp only [RingEquiv.trans_apply,MvPolynomial.mapEquiv_apply,MvPolynomial.map_C,RingEquiv.coe_toRingHom,
    stepCenterEquiv_symm_mk]
  rw [show scalarRed (rJ x) (rJ r) = Ideal.Quotient.mk _ (rJ r) from rfl,coordinateQuotEquiv_C,
    Ideal.quotEquivOfEq_mk,c.map_C]

theorem oldVariablesOverNewCenter_X (i : Fin n) :
    oldVariablesOverNewCenter J x c (MvPolynomial.X i) =
      scalarRed a (normalLinearInitial J (c.generators i)) := by
  unfold oldVariablesOverNewCenter
  simp only [RingEquiv.trans_apply,MvPolynomial.mapEquiv_apply,MvPolynomial.map_X,
    coordinateQuotEquiv_X,Ideal.quotEquivOfEq_mk,c.map_X]

theorem specialize_extendedDirection (I : Ideal R) (v : I) :
    specialize I (extendedDirection I v) = normalLinearInitial I v :=
  specialize_positiveEmbedding I _

theorem normalIncl_initial (v : J) :
    normalIncl J x (normalLinearInitial J v) = normalLinearInitial K ⟨v.val,(le_sup_left : J ≤ K) v.property⟩ := by
  rw [← specialize_extendedDirection,normalIncl_specialize,← specialize_extendedDirection]
  rfl

def extendGenerators : Fin (n+1) → ↥(K : Ideal R) :=
  Fin.cons ⟨x,(le_sup_right : Ideal.span (singleton x : Set R) ≤ K) (Ideal.subset_span (Set.mem_singleton x))⟩
    (fun i ↦ ⟨(c.generators i).val,(le_sup_left : J ≤ K) (c.generators i).property⟩)

theorem extendGenerators_span : Ideal.span (Set.range fun i ↦ (extendGenerators J x c i).val) = K := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (extendGenerators J x c i).property
  · apply sup_le
    · refine le_trans c.span_eq.symm.le ?_
      apply Ideal.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact Ideal.subset_span ⟨i.succ,by simp [extendGenerators]⟩
    · apply Ideal.span_le.mpr
      rintro _ (rfl : _ = x)
      exact Ideal.subset_span ⟨0,by simp [extendGenerators]⟩

include c in
theorem scalar_regularity (hx : IsRegular (rJ x)) : IsRegular a := by
  rw [← center_eq J x c]
  exact regular_coordinate_scalar (B := normalRing J) (rJ x) c.equiv hx

def extendCoordinateEquiv (hx : IsRegular (rJ x)) :
    MvPolynomial (Fin (n+1)) (R ⧸ K) ≃+* normalRing K :=
  ((MvPolynomial.finSuccEquiv (R ⧸ K) n).toRingEquiv.trans
    (Polynomial.mapEquiv (oldVariablesOverNewCenter J x c))).trans
    (normalStepEquiv J x (scalar_regularity J x c hx))

def NormalCoordinates.extend (hx : IsRegular (rJ x)) : NormalCoordinates K (n+1) where
  generators := extendGenerators J x c
  span_eq := extendGenerators_span J x c
  equiv := extendCoordinateEquiv J x c hx
  map_C b := by
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective b
    have h : (MvPolynomial.finSuccEquiv (R ⧸ K) n) (MvPolynomial.C (rK r)) =
        Polynomial.C (MvPolynomial.C (rK r)) := AlgEquiv.commutes _ _
    change normalStepPoly J x ((Polynomial.mapEquiv _) ((MvPolynomial.finSuccEquiv _ n) _)) = _
    rw [h,Polynomial.mapEquiv_apply,Polynomial.map_C,RingEquiv.coe_toRingHom,oldVariablesOverNewCenter_C,
      normalStepPoly_C,normalStepCoeff_mk]
    rw [normalOverCenter_mk,normalOverCenter_mk,← specialize_constant J r,
      normalIncl_specialize,AlgHom.commutes,specialize_constant]
  map_X i := by
    change normalStepPoly J x ((Polynomial.mapEquiv _) ((MvPolynomial.finSuccEquiv _ n) _)) = _
    refine Fin.cases ?_ (fun i ↦ ?_) i
    · rw [MvPolynomial.finSuccEquiv_X_zero,Polynomial.mapEquiv_apply,Polynomial.map_X,normalStepPoly_X]
      exact specialize_extendedDirection _ _
    · rw [MvPolynomial.finSuccEquiv_X_succ,Polynomial.mapEquiv_apply,Polynomial.map_C,RingEquiv.coe_toRingHom,
        oldVariablesOverNewCenter_X,normalStepPoly_C,normalStepCoeff_mk,normalIncl_initial]
      rfl

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation