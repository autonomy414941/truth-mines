module

public import TruthMines.Core.MeasureTheory.GaugeTheory.InvariantPolynomials.JetRealization
public import TruthMines.Core.MeasureTheory.GaugeTheory.InvariantPolynomials.LocalGaugeTransformation
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! # The connection-jet chain rule for actual coordinate changes -/

@[expose] public section
noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.InvariantPolynomials

open scoped ContDiff
attribute [local instance 100] LieRing.ofAssociativeRing

variable {I A : Type*} [Fintype I] [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]

/-- The local connection covector, defined by its actual coordinate
coefficients through the standard basis. -/
def localConnectionCovector (a : I → (I → ℝ) → A) (x : I → ℝ) :
    (I → ℝ) →L[ℝ] A :=
  LinearMap.toContinuousLinearMap (jetLinearCoefficient (fun j => a j x))

/-- Ordinary local pullback of the connection one-form. -/
def localCoordinatePullback (φ : (I → ℝ) → (I → ℝ))
    (a : I → (I → ℝ) → A) (j : I) (y : I → ℝ) : A :=
  localConnectionCovector a (φ y) (fderiv ℝ φ y (Pi.basisFun ℝ I j))

private def coefficientTransport :
    (I → A) →L[ℝ] ((I → ℝ) →L[ℝ] A) :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp ((Pi.basisFun ℝ I).constr ℝ).toLinearMap)

private theorem covector_hasFDerivAt (a : I → (I → ℝ) → A) (x : I → ℝ)
    (ha : ∀j, DifferentiableAt ℝ (a j) x) :
    HasFDerivAt (localConnectionCovector a)
      (coefficientTransport.comp (ContinuousLinearMap.pi (fun j => fderiv ℝ (a j) x))) x := by
  exact coefficientTransport.hasFDerivAt.comp x (hasFDerivAt_pi.mpr (fun j => (ha j).hasFDerivAt))

private theorem covector_derivative_bilinear (a : I → (I → ℝ) → A) (x : I → ℝ)
    (v w : I → ℝ) :
    (coefficientTransport.comp (ContinuousLinearMap.pi (fun j => fderiv ℝ (a j) x))) v w =
      jetBilinearCoefficient (localConnectionFirstJet (Pi.basisFun ℝ I) a x).D v w := by
  let K : (I → ℝ) →L[ℝ] ((I → ℝ) →L[ℝ] A) :=
    coefficientTransport.comp (ContinuousLinearMap.pi (fun j => fderiv ℝ (a j) x))
  let B : (I → ℝ) →ₗ[ℝ] (I → ℝ) →ₗ[ℝ] A :=
    (ContinuousLinearMap.coeLM ℝ).comp K.toLinearMap
  have hB : B = jetBilinearCoefficient (localConnectionFirstJet (Pi.basisFun ℝ I) a x).D := by
    apply (Pi.basisFun ℝ I).ext
    intro i
    apply (Pi.basisFun ℝ I).ext
    intro j
    change jetLinearCoefficient (fun k => fderiv ℝ (a k) x (Pi.basisFun ℝ I i)) (Pi.basisFun ℝ I j) =
      jetBilinearCoefficient (fun l k => fderiv ℝ (a k) x (Pi.basisFun ℝ I l))
        (Pi.basisFun ℝ I i) (Pi.basisFun ℝ I j)
    unfold jetBilinearCoefficient jetLinearCoefficient
    simp only [Module.Basis.constr_basis]
  exact congrArg (fun b : (I → ℝ) →ₗ[ℝ] (I → ℝ) →ₗ[ℝ] A => b v w) hB

theorem localCoordinatePullback_differentiableAt
    (φ : (I → ℝ) → (I → ℝ)) (a : I → (I → ℝ) → A) (x : I → ℝ)
    (hφ : ContDiffAt ℝ 2 φ x) (ha : ∀ j, DifferentiableAt ℝ (a j) (φ x)) (j : I) :
    DifferentiableAt ℝ (localCoordinatePullback φ a j) x := by
  have hφ' : DifferentiableAt ℝ φ x := hφ.differentiableAt (by norm_num)
  have hφ'' : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  have hc := (covector_hasFDerivAt a (φ x) ha).differentiableAt.comp x hφ'
  exact hc.clm_apply (hφ''.clm_apply (differentiableAt_const (Pi.basisFun ℝ I j)))

/-- Actual composition and second derivative chain rule for pulling
back a connection by a C² coordinate map with invertible first
derivative. Both the first derivative and the true Hessian are the
components of its coordinate two-jet. -/
theorem localConnectionFirstJet_coordinatePullback
    (φ : (I → ℝ) → (I → ℝ)) (a : I → (I → ℝ) → A) (x : I → ℝ)
    (q : CoordinateSecondJet (I → ℝ))
    (hφ : ContDiffAt ℝ 2 φ x) (ha : ∀ j, DifferentiableAt ℝ (a j) (φ x))
    (hQ : ∀ v, fderiv ℝ φ x v = q.linear v)
    (hH : ∀ v w, fderiv ℝ (fderiv ℝ φ) x v w = q.hessian v w) :
    localConnectionFirstJet (Pi.basisFun ℝ I) (localCoordinatePullback φ a) x =
      coordinateJetPullback q (localConnectionFirstJet (Pi.basisFun ℝ I) a (φ x)) := by
  have hφ' : DifferentiableAt ℝ φ x := hφ.differentiableAt (by norm_num)
  have hφ'' : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  apply ConnectionFirstJet.ext
  · funext j
    change localConnectionCovector a (φ x) (fderiv ℝ φ x (Pi.basisFun ℝ I j)) =
      jetLinearCoefficient (fun j => a j (φ x)) (q.linear (Pi.basisFun ℝ I j))
    rw [hQ]
    rfl
  · funext i j
    let K := coefficientTransport.comp (ContinuousLinearMap.pi (fun j => fderiv ℝ (a j) (φ x)))
    have hcov : HasFDerivAt (fun y => localConnectionCovector a (φ y))
        (K.comp (fderiv ℝ φ x)) x :=
      (covector_hasFDerivAt a (φ x) ha).comp x hφ'.hasFDerivAt
    have hdir : HasFDerivAt (fun y => fderiv ℝ φ y (Pi.basisFun ℝ I j))
        ((fderiv ℝ (fderiv ℝ φ) x).flip (Pi.basisFun ℝ I j)) x := by
      simpa using hφ''.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.basisFun ℝ I j) x)
    have ht := (hcov.clm_apply hdir).fderiv
    change fderiv ℝ (fun y => localConnectionCovector a (φ y)
      (fderiv ℝ φ y (Pi.basisFun ℝ I j))) x (Pi.basisFun ℝ I i) = _
    rw [ht]
    change localConnectionCovector a (φ x)
        (fderiv ℝ (fderiv ℝ φ) x (Pi.basisFun ℝ I i) (Pi.basisFun ℝ I j)) +
      K (fderiv ℝ φ x (Pi.basisFun ℝ I i)) (fderiv ℝ φ x (Pi.basisFun ℝ I j)) = _
    rw [hH,hQ,hQ,covector_derivative_bilinear]
    change jetLinearCoefficient (fun j => a j (φ x)) (q.hessian (Pi.basisFun ℝ I i) (Pi.basisFun ℝ I j)) +
        jetBilinearCoefficient (localConnectionFirstJet (Pi.basisFun ℝ I) a (φ x)).D
          (q.linear (Pi.basisFun ℝ I i)) (q.linear (Pi.basisFun ℝ I j)) =
      jetBilinearCoefficient (localConnectionFirstJet (Pi.basisFun ℝ I) a (φ x)).D
          (q.linear (Pi.basisFun ℝ I i)) (q.linear (Pi.basisFun ℝ I j)) +
        jetLinearCoefficient (fun j => a j (φ x)) (q.hessian (Pi.basisFun ℝ I i) (Pi.basisFun ℝ I j))
    exact add_comm _ _

end TruthMines.Core.MeasureTheory.GaugeTheory.InvariantPolynomials
