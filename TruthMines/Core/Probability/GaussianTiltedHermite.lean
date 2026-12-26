/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Tactic.Ring

/-! # Exact tilted standard Gaussian moments via native Hermite polynomials -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Complex Polynomial Matrix Finset
open scoped BigOperators
namespace TruthMines.Core.Probability.GaussianSpectral

abbrev standardNormal : Measure ℝ := gaussianReal 0 1

theorem gaussianTiltedMoment (n : ℕ) (z : ℂ) :
    (∫ x : ℝ,(x:ℂ)^n*Complex.exp (z*x) ∂standardNormal)=
      (-Complex.I)^n * aeval (Complex.I*z) (hermite n)*Complex.exp (z^2/2) := by
  induction n generalizing z with
  | zero =>
    simpa [standardNormal,complexMGF] using
      (complexMGF_id_gaussianReal (μ:=0) (v:=1) z)
  | succ n ih =>
    have hd := hasDerivAt_integral_pow_mul_exp (X:=id) (μ:=standardNormal)
      (z:=z) (by simp [standardNormal,integrableExpSet_id_gaussianReal]) n
    simp only [id_eq] at hd
    rw [show (fun u : ℂ=>∫ x : ℝ,(x:ℂ)^n*Complex.exp (u*x) ∂standardNormal)=
      (fun u=> (-Complex.I)^n * aeval (Complex.I*u) (hermite n)*Complex.exp (u^2/2)) from funext ih] at hd
    have hp : HasDerivAt (fun u : ℂ=>aeval (Complex.I*u) (hermite n))
        ((aeval (Complex.I*z) (derivative (hermite n)))*Complex.I) z := by
      simpa [Function.comp_def] using
        ((hermite n).hasDerivAt_aeval (Complex.I*z)).comp z ((hasDerivAt_id z).const_mul Complex.I)
    have hq : HasDerivAt (fun u : ℂ=>u^2/2) z z := by
      convert ((hasDerivAt_id z).pow 2).div_const 2 using 1 <;> simp <;> ring
    have hx : HasDerivAt (fun u : ℂ=>Complex.exp (u^2/2)) (Complex.exp (z^2/2)*z) z :=
      (Complex.hasDerivAt_exp _).comp z hq
    rw [hd.unique ((hp.const_mul ((-Complex.I)^n)).mul hx),hermite_succ,map_sub,map_mul,aeval_X,pow_succ]
    ring_nf
    rw [Complex.I_sq]
    ring

theorem integrable_gaussianTiltedMonomial (n : ℕ) (z : ℂ) :
    Integrable (fun x : ℝ=>(x:ℂ)^n*Complex.exp (z*x)) standardNormal := by
  exact integrable_pow_mul_cexp_of_re_mem_interior_integrableExpSet
    (X:=id) (μ:=standardNormal) (z:=z) (by simp [standardNormal,integrableExpSet_id_gaussianReal]) n

theorem det_hermite_evaluation {N : ℕ} (a : Fin N→ℂ) :
    (Matrix.of fun i j=>aeval (a i) (hermite j.val)).det=(Matrix.vandermonde a).det := by
  let C : Matrix (Fin N) (Fin N) ℂ := fun i j=>((hermite j.val).coeff i.val:ℂ)
  have hC : C.IsUpperTriangular := by
    intro i j hij
    change ((hermite j.val).coeff i.val:ℂ)=0
    rw [coeff_hermite_of_lt (show j.val < i.val from hij),Int.cast_zero]
  have hdet : C.det=1 := by
    rw [Matrix.det_of_isUpperTriangular hC]
    simp [C]
  have hm : (Matrix.of fun i j=>aeval (a i) (hermite j.val))=Matrix.vandermonde a*C := by
    ext i j
    change aeval (a i) (hermite j.val)=(Matrix.vandermonde a*C) i j
    rw [aeval_eq_sum_range' (p:=hermite j.val) (n:=N) (by rw [natDegree_hermite]; exact j.isLt)]
    simp_rw [zsmul_eq_mul]
    change (∑ x ∈ range N, (↑((hermite j.val).coeff x):ℂ)*a i ^ x) =
      ∑ k : Fin N,a i ^ k.val*(↑((hermite j.val).coeff k.val):ℂ)
    calc
      _ = ∑ k ∈ range N,a i ^ k * (↑((hermite j.val).coeff k):ℂ) := by
        apply sum_congr rfl
        intro k _
        ring
      _ = _ := (Fin.sum_univ_eq_sum_range (fun k : ℕ=>a i ^ k*(↑((hermite j.val).coeff k):ℂ)) N).symm
  rw [hm,Matrix.det_mul,hdet,mul_one]

theorem det_vandermonde_scale {N : ℕ} (a : Fin N→ℂ) (z : ℂ) :
    (Matrix.vandermonde (fun i=>z*a i)).det=
      (∏ j : Fin N,z^j.val)*(Matrix.vandermonde a).det := by
  have h : Matrix.vandermonde (fun i=>z*a i)=Matrix.vandermonde a*Matrix.diagonal (fun j : Fin N=>z^j.val) := by
    ext i j
    simp [Matrix.vandermonde,mul_pow,mul_comm]
  rw [h,Matrix.det_mul,Matrix.det_diagonal,mul_comm]

theorem det_gaussianTiltedMoment {N : ℕ} (a : Fin N→ℂ) :
    (Matrix.of fun i j=>(∫ x : ℝ,(x:ℂ)^j.val*Complex.exp (a i*x) ∂standardNormal)).det=
      (∏ i,Complex.exp ((a i)^2/2))*(Matrix.vandermonde a).det := by
  let E : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal (fun i=>Complex.exp ((a i)^2/2))
  let H : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j=>aeval (Complex.I*a i) (hermite j.val)
  let D : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal (fun j=>(-Complex.I)^j.val)
  have he : (Matrix.of fun i j=>(∫ x : ℝ,(x:ℂ)^j.val*Complex.exp (a i*x) ∂standardNormal))=E*H*D := by
    ext i j
    change (∫ x : ℝ,(x:ℂ)^j.val*Complex.exp (a i*x) ∂standardNormal)=(E*H*D) i j
    rw [gaussianTiltedMoment]
    simp [E,H,D,Matrix.mul_diagonal,Matrix.diagonal_mul]
    ring
  rw [he,Matrix.det_mul,Matrix.det_mul]
  change (Matrix.diagonal _).det* (Matrix.of _).det*(Matrix.diagonal _).det=_
  rw [Matrix.det_diagonal,det_hermite_evaluation,Matrix.det_diagonal,det_vandermonde_scale]
  rw [mul_assoc,mul_assoc,mul_comm (a:=(Matrix.vandermonde a).det),← mul_assoc (a:=∏ j : Fin N,Complex.I^j.val),
    ← prod_mul_distrib]
  have h (j : Fin N) : Complex.I^j.val*(-Complex.I)^j.val=1 := by rw [← mul_pow,mul_neg,←pow_two,Complex.I_sq,neg_neg,one_pow]
  simp_rw [h,prod_const_one,one_mul]

end TruthMines.Core.Probability.GaussianSpectral
