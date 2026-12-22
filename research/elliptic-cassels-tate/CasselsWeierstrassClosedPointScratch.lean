import CasselsWeierstrassGenericPointScratch
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.FieldTheory.IsAlgClosed.Basic

set_option autoImplicit false
noncomputable section

namespace CasselsWeierstrassClosedPointScratch

open WeierstrassCurve Affine Polynomial
open CasselsWeierstrassGenericPointScratch
open scoped Polynomial.Bivariate

variable {F : Type} [Field F] (W : WeierstrassCurve.Affine F)
local notation "Crd" => W.CoordinateRing

private def pointX : Crd := AdjoinRoot.of W.polynomial X
private def pointY : Crd := AdjoinRoot.root W.polynomial

private theorem evaluation_equation (e : Crd →ₐ[F] F) :
    W.Equation (e (pointX W)) (e (pointY W)) := by
  change (W.baseChange F).Equation _ _
  rw [equation_iff_eval₂ W]
  have h : e.toRingHom.comp (AdjoinRoot.of W.polynomial) =
      (Polynomial.aeval (e (pointX W)) : F[X] →ₐ[F] F).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro a
      change e (algebraMap F Crd a) = Polynomial.aeval (e (pointX W)) (C a)
      rw [AlgHom.commutes,Polynomial.aeval_C]
    · exact (Polynomial.aeval_X _).symm
  rw [← h,pointY]
  change W.polynomial.eval₂ (e.toRingHom.comp (AdjoinRoot.of W.polynomial))
    (e.toRingHom (AdjoinRoot.root W.polynomial)) = 0
  rw [← Polynomial.hom_eval₂,AdjoinRoot.eval₂_root,map_zero]

private theorem eval_XClass (e : Crd →ₐ[F] F) :
    e (CoordinateRing.XClass W (e (pointX W))) = 0 := by
  change e ((AdjoinRoot.of W.polynomial) (X - C (e (pointX W)))) = 0
  rw [map_sub,map_sub]
  change e (pointX W) - e (algebraMap F Crd (e (pointX W))) = 0
  rw [AlgHom.commutes]
  exact sub_self _

private theorem eval_YClass (e : Crd →ₐ[F] F) :
    e (CoordinateRing.YClass W (C (e (pointY W)))) = 0 := by
  change e ((AdjoinRoot.mk W.polynomial) (Y - C (C (e (pointY W))))) = 0
  rw [map_sub,map_sub]
  change e (pointY W) - e (algebraMap F Crd (e (pointY W))) = 0
  rw [AlgHom.commutes]
  exact sub_self _

/-- Every maximal ideal of the actual smooth affine coordinate ring
over an algebraically closed field is the actual ideal of an affine
point. Its proof uses Zariski's lemma on the residue field, not a
definition restricting the spectrum to rational points. -/
theorem maximal_eq_XYIdeal [IsAlgClosed F] [W.IsElliptic]
    (I : Ideal Crd) [I.IsMaximal] :
    ∃ x y : F, W.Nonsingular x y ∧ I = CoordinateRing.XYIdeal W x (C y) := by
  letI : Field (Crd ⧸ I) := Ideal.Quotient.field I
  letI : Module.Finite F[X] Crd := Module.Finite.of_basis (CoordinateRing.basis W)
  letI : Algebra.FiniteType F[X] Crd := inferInstance
  letI : Algebra.FiniteType F Crd := Algebra.FiniteType.trans (S := F[X]) inferInstance inferInstance
  letI : Module.Finite F (Crd ⧸ I) := finite_of_finite_type_of_isJacobsonRing F (Crd ⧸ I)
  let e : F ≃ₐ[F] (Crd ⧸ I) :=
    AlgEquiv.ofBijective (Algebra.ofId F (Crd ⧸ I))
      (IsAlgClosed.algebraMap_bijective_of_isIntegral)
  let φ : Crd →ₐ[F] F := e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ F I)
  let x := φ (pointX W)
  let y := φ (pointY W)
  have hφ (z : Crd) : φ z = 0 ↔ z ∈ I := by
    change e.symm (Ideal.Quotient.mk I z) = 0 ↔ _
    constructor
    · intro hz
      exact Ideal.Quotient.eq_zero_iff_mem.mp (e.symm.injective
        (hz.trans (map_zero e.symm).symm))
    · intro hz
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hz,map_zero]
  have he : W.Equation x y := evaluation_equation W φ
  let J := CoordinateRing.XYIdeal W x (C y)
  have hJI : J ≤ I := by
    apply Ideal.span_le.mpr
    intro z hz
    change z ∈ ({CoordinateRing.XClass W x,CoordinateRing.YClass W (C y)} : Set Crd) at hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact (hφ _).mp (eval_XClass W φ)
    · obtain rfl := Set.mem_singleton_iff.mp hz
      exact (hφ _).mp (eval_YClass W φ)
  let E : (Crd ⧸ J) ≃ₐ[F] F := CoordinateRing.quotientXYIdealEquiv (show W.polynomial.evalEval x y = 0 from he)
  have hJ : J.IsMaximal := Ideal.Quotient.maximal_of_isField J
    (E.toRingEquiv.isField (Field.toIsField F))
  exact ⟨x,y,(Affine.equation_iff_nonsingular (W := W)).mp he,
    (hJ.eq_of_le (Ideal.IsMaximal.ne_top inferInstance) hJI).symm⟩

#print axioms maximal_eq_XYIdeal

end CasselsWeierstrassClosedPointScratch
