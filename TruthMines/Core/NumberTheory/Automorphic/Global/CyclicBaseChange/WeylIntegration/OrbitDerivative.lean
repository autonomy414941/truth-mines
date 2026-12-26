/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration.AdaptedTorusCoordinates

/-!
# Strict derivative of the twisted conjugation chart

The derivative is the identity on the fixed torus algebra and
the twisted adjoint difference on its tangent quotient. Its exact
determinant is the intrinsic twisted Weyl discriminant.
-/

@[expose] public section
noncomputable section

open Matrix Module
open scoped Matrix.Norms.Operator RightActions
open TruthMines.Core.NumberTheory.Automorphic.Shintani

namespace TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration

variable {F E : Type*} [NontriviallyNormedField F] [NontriviallyNormedField E]
variable [NormedAlgebra F E] [CompleteSpace F] [CompleteSpace E]
variable [FiniteDimensional F E] [IsGalois F E]
variable {n : ℕ}
local notation "B" => GeneralLinearGroup (Fin n) F
local notation "G" => GeneralLinearGroup (Fin n) E
local notation "ME" => Matrix (Fin n) (Fin n) E
local notation "φ" => GeneralLinearGroup.map (algebraMap F E)

def fixedProjection (σ : Gal(E/F)) (δ : G) : End F ME :=
  (twistedLieTorus σ δ).projection _ (twistedComplement_isCompl σ δ)

def transverseProjection (σ : Gal(E/F)) (δ : G) : End F ME :=
  LinearMap.id - fixedProjection σ δ

def orbitDifferential (σ : Gal(E/F)) (δ : G) : End F ME :=
  LinearMap.id - (twistedAdjoint σ δ).comp (transverseProjection σ δ)

omit [CompleteSpace F] [CompleteSpace E] [IsGalois F E] in
theorem orbitDifferential_det (σ : Gal(E/F)) (δ : G) :
    (orbitDifferential σ δ).det = twistedWeylDiscriminant σ δ := by
  exact det_fixed_projection (twistedAdjoint σ δ) (fixedProjection σ δ)
    (twistedLieTorus σ δ) (twistedAdjoint_fixes_lieTorus σ δ)
    (fun _ hx=>Submodule.projection_apply_of_mem_left _ hx)
    (fun x=>Submodule.projection_apply_mem _ x)

/-- An actual invertible linear map, with determinant the twisted Weyl
discriminant, at any regular exact norm. -/
def orbitDifferentialEquiv (σ : Gal(E/F)) (hσ : Subgroup.zpowers σ=⊤)
    (δ : G) (u : B) (hu : u.val.charpoly.Separable) (hN : cyclicNorm σ n δ=φ u)
    [CharZero F] : ME ≃L[F] ME := by
  let L := orbitDifferential σ δ
  have hdet : L.det ≠ 0 := by
    rw [show L.det=(orbitDifferential σ δ).det from rfl,orbitDifferential_det]
    exact twistedWeylDiscriminant_ne_zero σ hσ δ u hu hN
  have hk : L.ker=⊥ := by
    by_contra h; exact hdet ((LinearMap.det_eq_zero_iff_ker_ne_bot).2 h)
  have hi : Function.Injective L := LinearMap.ker_eq_bot.mp hk
  exact (LinearEquiv.ofBijective L ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi⟩).toContinuousLinearEquiv

/-- The matrix expression of the twisted conjugation chart, after right
translation by the inverse norm lift. The negative complement coordinate
corresponds to inversion in the native left quotient. -/
def orbitMatrixChart (σ : Gal(E/F)) (δ : G) (x : ME) : ME :=
  Ring.inverse (1-transverseProjection σ δ x) *
    (1+fixedProjection σ δ x) *
    (1-twistedAdjoint σ δ (transverseProjection σ δ x)) - 1

omit [CompleteSpace F] [CompleteSpace E] [FiniteDimensional F E] [IsGalois F E] in
@[simp] theorem orbitMatrixChart_zero (σ : Gal(E/F)) (δ : G) :
    orbitMatrixChart σ δ 0=0 := by simp [orbitMatrixChart,Ring.inverse_one]

private theorem strictInverseProduct {k A : Type*} [NontriviallyNormedField k]
    [NormedRing A] [NormedAlgebra k A] [CompleteSpace A] (P Q R : A →L[k] A) :
    HasStrictFDerivAt
      (fun x => Ring.inverse (1-Q x)*(1+P x)*(1-R x)-1) (Q+P-R) 0 := by
  have h₁ : HasStrictFDerivAt (fun x => 1-Q x) (-Q) 0 := by
    have he : (fun x => 1+(-⇑Q) x) = (fun x => 1-Q x) := by
      funext x
      exact (sub_eq_add_neg _ _).symm
    rw [← he]
    exact (Q.hasStrictFDerivAt (x:=0)).neg.const_add 1
  have h₂ : HasStrictFDerivAt (fun x => 1+P x) P 0 := (P.hasStrictFDerivAt (x:=0)).const_add 1
  have h₃ : HasStrictFDerivAt (fun x => 1-R x) (-R) 0 := by
    have he : (fun x => 1+(-⇑R) x) = (fun x => 1-R x) := by
      funext x
      exact (sub_eq_add_neg _ _).symm
    rw [← he]
    exact (R.hasStrictFDerivAt (x:=0)).neg.const_add 1
  have hinv : HasStrictFDerivAt (@Ring.inverse A _) (-ContinuousLinearMap.id k A) 1 := by
    have hi := hasStrictFDerivAt_ringInverse (𝕜:=k) (1:Aˣ)
    apply hi.congr_fderiv
    apply ContinuousLinearMap.ext
    intro z
    change -(1*z*1) = -z
    simp
  have h₁' : HasStrictFDerivAt (fun x => Ring.inverse (1-Q x)) Q 0 := by
    have hi : HasStrictFDerivAt (@Ring.inverse A _) (-ContinuousLinearMap.id k A) (1-Q 0) := by
      simpa using hinv
    apply (hi.comp 0 h₁).congr_fderiv
    apply ContinuousLinearMap.ext
    intro z
    change -(-Q z)=Q z
    exact neg_neg _
  have hd := ((h₁'.mul' h₂).mul' h₃).sub_const 1
  apply hd.congr_fderiv
  apply ContinuousLinearMap.ext
  intro x
  change (Ring.inverse (1-Q 0)*(1+P 0))*(-R x) +
      (Ring.inverse (1-Q 0)*P x + Q x*(1+P 0))*(1-R 0) =
        Q x+P x-R x
  simp only [map_zero,sub_zero,add_zero,Ring.inverse_one,one_mul,mul_one]
  abel

omit [CompleteSpace E] in
theorem orbitMatrixChart_strictDerivative (σ : Gal(E/F)) (δ : G) :
    HasStrictFDerivAt (orbitMatrixChart σ δ) (LinearMap.toContinuousLinearMap (orbitDifferential σ δ)) 0 := by
  let : UniformSpace ME := PseudoMetricSpace.toUniformSpace
  let : CompleteSpace ME := FiniteDimensional.complete F ME
  let P := (LinearMap.toContinuousLinearMap (fixedProjection σ δ))
  let Q := (LinearMap.toContinuousLinearMap (transverseProjection σ δ))
  let TQ := (LinearMap.toContinuousLinearMap (twistedAdjoint σ δ)).comp Q
  have hd := strictInverseProduct P Q TQ
  apply hd.congr_fderiv
  apply ContinuousLinearMap.ext
  intro x
  change (x-fixedProjection σ δ x)+fixedProjection σ δ x-
    twistedAdjoint σ δ (x-fixedProjection σ δ x)=x-twistedAdjoint σ δ (x-fixedProjection σ δ x)
  abel

end TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration
