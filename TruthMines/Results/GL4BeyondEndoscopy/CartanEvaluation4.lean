-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.RealCyclicCentralizer4
public import Mathlib.LinearAlgebra.Vandermonde

/-! # Real evaluation of the actual quartic companion algebra

The distinct-root evaluation map identifies the polynomial commutant with
the three genuine real Cartan algebras. Complex coordinates occur in real
and imaginary pairs; each such pair contributes a factor of two to the
comparison with the complex Vandermonde determinant. This is the correction
required by the self-dual complex Haar normalization.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix Polynomial
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta
open scoped Classical Matrix BigOperators Polynomial ComplexConjugate

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "M4" => Matrix (Fin 4) (Fin 4) ℝ
local notation "C4" => Matrix (Fin 4) (Fin 4) ℂ
local notation "V4" => Fin 4 → ℝ

/-- Coefficients of the genuine companion of the Steinberg polynomial. -/
def quarticCompanionCoeff4 {R : Type*} [Ring R] (b : Fin 3 → R) (c : R) : Fin 4 → R :=
  ![-c, b 2, -b 1, b 0]

theorem quarticCompanion_charpoly4 {R : Type*} [CommRing R] (b : Fin 3 → R) (c : R) :
    (companionMatrix4 (quarticCompanionCoeff4 b c)).charpoly = steinbergCharPoly 4 b c := by
  rw [companionMatrix4_charpoly,steinbergCharPoly4_eq]
  change X^4 - C (b 0)*X^3 - C (-b 1)*X^2 - C (b 2)*X - C (-c) = _
  rw [map_neg,map_neg]
  ring

/-- Real evaluation matrices of the polynomial power basis. -/
def splitEvaluation4 (u : V4) : M4 := Matrix.vandermonde u

def mixedEvaluation4 (a b : ℝ) (z : ℂ) : M4 :=
  fun i j => ![a ^ j.val, b ^ j.val, (z ^ j.val).re, (z ^ j.val).im] i

def ellipticEvaluation4 (z w : ℂ) : M4 :=
  fun i j => ![(z ^ j.val).re, (z ^ j.val).im, (w ^ j.val).re, (w ^ j.val).im] i

private def mixedComplexification4 : C4 :=
  !![1,0,0,0; 0,1,0,0; 0,0,1,Complex.I; 0,0,1,-Complex.I]

private def ellipticComplexification4 : C4 :=
  !![1,Complex.I,0,0; 1,-Complex.I,0,0; 0,0,1,Complex.I; 0,0,1,-Complex.I]

private theorem det_mixedComplexification4 : mixedComplexification4.det = -2 * Complex.I := by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
  norm_num [mixedComplexification4,Matrix.det_fin_three,Matrix.submatrix,Fin.succAbove]
  ring

private theorem det_ellipticComplexification4 : ellipticComplexification4.det = (-2 * Complex.I)^2 := by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
  norm_num [ellipticComplexification4,Matrix.det_fin_three,Matrix.submatrix,Fin.succAbove]
  linear_combination -2 * Complex.I_sq

private theorem real_imag_conjugate4 (q : ℂ) :
    (q.re : ℂ) + -(Complex.I * (q.im : ℂ)) = conj q := by
  apply Complex.ext <;> simp

private theorem mixedComplexification_mul4 (a b : ℝ) (z : ℂ) :
    mixedComplexification4 * (mixedEvaluation4 a b z).map Complex.ofRealHom =
      Matrix.vandermonde ![(a : ℂ),(b : ℂ),z,conj z] := by
  ext i j
  fin_cases i <;> simp [mixedComplexification4,mixedEvaluation4,Matrix.mul_apply,
    Matrix.vandermonde_apply,Fin.sum_univ_four]
  · apply Complex.ext <;> simp
  · rw [← map_pow (starRingEnd ℂ)]
    exact real_imag_conjugate4 _

private theorem ellipticComplexification_mul4 (z w : ℂ) :
    ellipticComplexification4 * (ellipticEvaluation4 z w).map Complex.ofRealHom =
      Matrix.vandermonde ![z,conj z,w,conj w] := by
  ext i j
  fin_cases i <;> simp [ellipticComplexification4,ellipticEvaluation4,Matrix.mul_apply,
    Matrix.vandermonde_apply,Fin.sum_univ_four]
  · apply Complex.ext <;> simp
  · rw [← map_pow (starRingEnd ℂ)]
    exact real_imag_conjugate4 _
  · apply Complex.ext <;> simp
  · rw [← map_pow (starRingEnd ℂ)]
    exact real_imag_conjugate4 _

theorem det_vandermonde4 {R : Type*} [CommRing R] (z : Fin 4 → R) :
    (Matrix.vandermonde z).det =
      (z 1 - z 0) * (z 2 - z 0) * (z 3 - z 0) *
        (z 2 - z 1) * (z 3 - z 1) * (z 3 - z 2) := by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
  norm_num [Matrix.vandermonde_apply,Matrix.det_fin_three,Matrix.submatrix,Fin.succAbove]
  ring

/-- The Vandermonde modulus is precisely the square root of the actual
universal quartic discriminant of the four roots. -/
theorem vandermonde_norm_eq_sqrt_disc4 (b : Fin 3 → ℝ) (c : ℝ) (z : Fin 4 → ℂ)
    (hb : (fun i => (b i : ℂ)) = vietaQuarticB (z 0) (z 1) (z 2) (z 3))
    (hc : (c : ℂ) = z 0*z 1*z 2*z 3) :
    ‖(Matrix.vandermonde z).det‖ = Real.sqrt |quarticDiscPoly b c| := by
  have hD : ((quarticDiscPoly b c : ℝ) : ℂ) = (Matrix.vandermonde z).det ^ 2 := by
    rw [show ((quarticDiscPoly b c : ℝ) : ℂ) = quarticDiscPoly (fun i => (b i : ℂ)) (c : ℂ) from
      map_quarticDiscPoly Complex.ofRealHom b c, hb, hc, quarticDiscPoly_vieta,
      det_vandermonde4]
    ring
  have h := congrArg norm hD
  rw [Complex.norm_real,Real.norm_eq_abs,norm_pow] at h
  rw [h,Real.sqrt_sq (norm_nonneg _)]

/-- The factor of two for a complex block is the determinant of its real
and imaginary change of coordinates, even for arbitrary real parameters. -/
theorem mixedEvaluation_abs_det4 (a b : ℝ) (z : ℂ) :
    2 * |(mixedEvaluation4 a b z).det| = ‖(Matrix.vandermonde ![(a : ℂ),(b : ℂ),z,conj z]).det‖ := by
  have h := congrArg (fun A : C4 => ‖A.det‖) (mixedComplexification_mul4 a b z)
  have hm : ((mixedEvaluation4 a b z).map Complex.ofRealHom).det =
      ((mixedEvaluation4 a b z).det : ℂ) := (RingHom.map_det Complex.ofRealHom _).symm
  rw [Matrix.det_mul,det_mixedComplexification4,hm,norm_mul,norm_mul,norm_neg,
    Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs] at h
  norm_num at h
  exact h

theorem ellipticEvaluation_abs_det4 (z w : ℂ) :
    4 * |(ellipticEvaluation4 z w).det| = ‖(Matrix.vandermonde ![z,conj z,w,conj w]).det‖ := by
  have h := congrArg (fun A : C4 => ‖A.det‖) (ellipticComplexification_mul4 z w)
  have hm : ((ellipticEvaluation4 z w).map Complex.ofRealHom).det =
      ((ellipticEvaluation4 z w).det : ℂ) := (RingHom.map_det Complex.ofRealHom _).symm
  rw [Matrix.det_mul,det_ellipticComplexification4,hm,norm_mul,norm_pow,norm_mul,norm_neg,
    Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs] at h
  norm_num at h
  exact h

/-- Root evaluation is an intertwiner of the actual companion action over
any coefficient ring. -/
theorem vandermonde_mul_companion4 {R : Type*} [CommRing R]
    (b : Fin 3 → R) (c : R) (z : Fin 4 → R)
    (hroot : ∀ i, z i ^ 4 - b 0 * z i ^ 3 + b 1 * z i ^ 2 - b 2 * z i + c = 0) :
    Matrix.vandermonde z * companionMatrix4 (quarticCompanionCoeff4 b c) =
      Matrix.diagonal z * Matrix.vandermonde z := by
  ext i j
  fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_four,Matrix.vandermonde_apply,
    companionMatrix4,quarticCompanionCoeff4,Matrix.diagonal_apply]
  all_goals first | (ring; done) | linear_combination -(hroot i)

private theorem mixedComplexification_intertwines4 (a b : ℝ) (z : ℂ) :
    mixedComplexification4 * (mixedMat4 a b z).map Complex.ofRealHom =
      Matrix.diagonal ![(a : ℂ),(b : ℂ),z,conj z] * mixedComplexification4 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mixedComplexification4,mixedMat4,Matrix.mul_apply,Fin.sum_univ_four,
      Matrix.diagonal_apply]
  all_goals apply Complex.ext <;> simp

private theorem ellipticComplexification_intertwines4 (z w : ℂ) :
    ellipticComplexification4 * (ellipticMat4 z w).map Complex.ofRealHom =
      Matrix.diagonal ![z,conj z,w,conj w] * ellipticComplexification4 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ellipticComplexification4,ellipticMat4,Matrix.mul_apply,Fin.sum_univ_four,
      Matrix.diagonal_apply]
  all_goals apply Complex.ext <;> simp

private theorem cancel_complexification4 (S : C4) (hS : S.det ≠ 0) (X Y : M4)
    (h : S * X.map Complex.ofRealHom = S * Y.map Complex.ofRealHom) : X = Y := by
  have hh := congrArg (fun A : C4 => S⁻¹*A) h
  have hc := Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hS)
  simp only [← Matrix.mul_assoc,hc,Matrix.one_mul] at hh
  ext i j
  exact Complex.ofReal_injective (congrArg (fun A : C4 => A i j) hh)

private theorem map_companionCoeff4 (b : Fin 3 → ℝ) (c : ℝ) :
    (companionMatrix4 (quarticCompanionCoeff4 b c)).map Complex.ofRealHom =
      companionMatrix4 (quarticCompanionCoeff4 (fun i => (b i : ℂ)) (c : ℂ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [companionMatrix4,quarticCompanionCoeff4]

/-- The real mixed Cartan is the actual matrix-action image of the companion,
not merely a formal equality of characteristic polynomials. -/
theorem mixedEvaluation_mul_companion4 (b : Fin 3 → ℝ) (c a₀ a₁ : ℝ) (z : ℂ)
    (hroot : ∀ x ∈ ({(a₀ : ℂ),(a₁ : ℂ),z,conj z} : Finset ℂ),
      x^4 - (b 0 : ℂ)*x^3 + (b 1 : ℂ)*x^2 - (b 2 : ℂ)*x + (c : ℂ) = 0) :
    mixedEvaluation4 a₀ a₁ z * companionMatrix4 (quarticCompanionCoeff4 b c) =
      mixedMat4 a₀ a₁ z * mixedEvaluation4 a₀ a₁ z := by
  apply cancel_complexification4 mixedComplexification4 (by rw [det_mixedComplexification4]; simp)
  rw [Matrix.map_mul,Matrix.map_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,
    mixedComplexification_mul4,map_companionCoeff4,mixedComplexification_intertwines4,
    Matrix.mul_assoc (Matrix.diagonal _),mixedComplexification_mul4]
  apply vandermonde_mul_companion4
  intro i
  apply hroot
  fin_cases i <;> simp

/-- The corresponding genuine real intertwiner for the two complex blocks. -/
theorem ellipticEvaluation_mul_companion4 (b : Fin 3 → ℝ) (c : ℝ) (z w : ℂ)
    (hroot : ∀ x ∈ ({z,conj z,w,conj w} : Finset ℂ),
      x^4 - (b 0 : ℂ)*x^3 + (b 1 : ℂ)*x^2 - (b 2 : ℂ)*x + (c : ℂ) = 0) :
    ellipticEvaluation4 z w * companionMatrix4 (quarticCompanionCoeff4 b c) =
      ellipticMat4 z w * ellipticEvaluation4 z w := by
  apply cancel_complexification4 ellipticComplexification4 (by rw [det_ellipticComplexification4]; simp)
  rw [Matrix.map_mul,Matrix.map_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,
    ellipticComplexification_mul4,map_companionCoeff4,ellipticComplexification_intertwines4,
    Matrix.mul_assoc (Matrix.diagonal _),ellipticComplexification_mul4]
  apply vandermonde_mul_companion4
  intro i
  apply hroot
  fin_cases i <;> simp

/-- In any of the Cartan charts, polynomial evaluation sends the whole
native centralizer into the polynomial algebra of the Cartan matrix. -/
theorem evaluation_mul_centralizer4 (d : V4) (S T : M4)
    (h : S * companionMatrix4 d = T * S) (a : V4) :
    S * companionCentralizerLinear4 d a = (∑ j : Fin 4, a j • T ^ j.val) * S := by
  have hpow (k : ℕ) : S * companionMatrix4 d ^ k = T ^ k * S := by
    induction k with
    | zero => simp
    | succ k hk => rw [pow_succ,← Matrix.mul_assoc,hk,Matrix.mul_assoc,h,← Matrix.mul_assoc,← pow_succ]
  change S * (∑ j : Fin 4, a j • companionMatrix4 d ^ j.val) = _
  rw [Matrix.mul_sum,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mul_smul,Matrix.smul_mul,hpow]

end TruthMines.Results.GL4BeyondEndoscopy
