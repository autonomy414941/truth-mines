/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.GaussianTiltedHermite
public import TruthMines.Core.MeasureTheory.Andreief
public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter.HarishChandraHermitian

/-! # Gaussian Vandermonde weight and its exact HCIZ orbital transform -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Equiv Matrix MeasureTheory ProbabilityTheory Complex Filter Topology
open scoped BigOperators NNReal ENNReal
namespace TruthMines.Core.Probability.GaussianSpectral
open TruthMines.Core.MeasureTheory.Andreief
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter
open TruthMines.Core.MeasureTheory.GaugeTheory.CompactGraph

variable {N : ℕ}

abbrev standardSpectralBase (N : ℕ) : Measure (Fin N→ℝ) :=
  Measure.pi (fun _=>standardNormal)

def vandermondeWeight (x : Fin N→ℝ) : ℝ := (Matrix.vandermonde x).det^2

def spectralNormalizer (N : ℕ) : ℝ := (N.factorial:ℝ)*∏ i : Fin N,(i.val.factorial:ℝ)

theorem spectralNormalizer_pos (N : ℕ) : 0<spectralNormalizer N := by
  unfold spectralNormalizer
  positivity

theorem vandermondeWeight_nonneg (x : Fin N→ℝ) : 0≤vandermondeWeight x := by
  unfold vandermondeWeight
  positivity

theorem vandermondeWeight_complex (x : Fin N→ℝ) :
    (vandermondeWeight x:ℂ)=(Matrix.vandermonde (fun i=>(x i:ℂ))).det^2 := by
  unfold vandermondeWeight
  rw [Complex.ofReal_pow,Matrix.det_vandermonde,Matrix.det_vandermonde]
  push_cast
  rfl

theorem detEvaluation_powers (x : Fin N→ℝ) :
    detEvaluation (fun i : Fin N=>fun y : ℝ=>(y:ℂ)^i.val) x=
      (Matrix.vandermonde (fun i=>(x i:ℂ))).det := by
  unfold detEvaluation
  rw [← Matrix.det_transpose]
  congr 1

theorem integrable_vandermondeWeight_of_moments (N : ℕ) (μ : Measure ℝ) [SigmaFinite μ]
    (hm : ∀ n : ℕ, Integrable (fun x : ℝ=>(x:ℂ)^n) μ) :
    Integrable (@vandermondeWeight N) (Measure.pi (fun _ : Fin N=>μ)) := by
  let f : Fin N→ℝ→ℂ := fun i x=>(x:ℂ)^i.val
  have hf (i j : Fin N) : Integrable (fun x=>f i x*f j x) μ := by
    simpa [f,pow_add] using hm (i.val+j.val)
  have h := (integrable_detEvaluation_product μ f f hf).re
  apply h.congr
  filter_upwards [] with x
  change (detEvaluation f x*detEvaluation f x).re = vandermondeWeight x
  rw [show detEvaluation f x=(Matrix.vandermonde (fun i=>(x i:ℂ))).det from detEvaluation_powers x,
    ← pow_two,← vandermondeWeight_complex]
  simp

theorem integrable_vandermondeWeight (N : ℕ) :
    Integrable (@vandermondeWeight N) (standardSpectralBase N) :=
  integrable_vandermondeWeight_of_moments N standardNormal
    (fun n=>by simpa using integrable_gaussianTiltedMonomial n 0)

theorem continuous_vandermondeWeight (N : ℕ) : Continuous (@vandermondeWeight N) := by
  unfold vandermondeWeight Matrix.vandermonde
  fun_prop

def realDiagonal (x : Fin N→ℝ) : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal (fun i=>(x i:ℂ))

theorem realDiagonal_hermitian (x : Fin N→ℝ) : (realDiagonal x).IsHermitian := by
  unfold realDiagonal
  simp [Matrix.IsHermitian]

theorem orbitalTrace_hermitian_im (A B : Matrix (Fin N) (Fin N) ℂ)
    (ha : A.IsHermitian) (hb : B.IsHermitian) : (A*B).trace.im=0 := by
  have he : star (A*B).trace=(A*B).trace := by
    rw [← Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,hb.eq,ha.eq,Matrix.trace_mul_comm]
  have hi := congrArg Complex.im he
  simp [Complex.star_def] at hi
  linarith

/-- Native Haar-conjugated diagonal matrix. -/
def orbitalDiagonal (x : Fin N→ℝ) (u : UN N) : Matrix (Fin N) (Fin N) ℂ :=
  u.val*realDiagonal x*u.valᴴ

theorem orbitalDiagonal_hermitian (x : Fin N→ℝ) (u : UN N) : (orbitalDiagonal x u).IsHermitian := by
  unfold orbitalDiagonal Matrix.IsHermitian
  simp [Matrix.conjTranspose_mul,Matrix.mul_assoc,(realDiagonal_hermitian x).eq]

theorem orbitalCharacter_norm (A : Matrix (Fin N) (Fin N) ℂ) (ha : A.IsHermitian)
    (x : Fin N→ℝ) (u : UN N) :
    ‖Complex.exp (Complex.I*(A*orbitalDiagonal x u).trace)‖=1 := by
  rw [Complex.norm_exp,Complex.mul_re]
  simp [orbitalTrace_hermitian_im A (orbitalDiagonal x u) ha (orbitalDiagonal_hermitian x u)]

theorem hcizUN_I_realDiagonal_norm_le (a x : Fin N→ℝ) [NeZero N] :
    ‖hcizUN Complex.I (realDiagonal a) (realDiagonal x)‖≤1 := by
  unfold hcizUN
  calc
    _ ≤ ∫ u : UN N,‖Complex.exp (Complex.I*(realDiagonal a*u.val*realDiagonal x*u.valᴴ).trace)‖ ∂unHaar N :=
      norm_integral_le_integral_norm _
    _ = 1 := by
      simp_rw [show ∀ u : UN N,‖Complex.exp (Complex.I*(realDiagonal a*u.val*realDiagonal x*u.valᴴ).trace)‖=1 from
        fun u=>by simpa [orbitalDiagonal,Matrix.mul_assoc] using
          orbitalCharacter_norm (realDiagonal a) (realDiagonal_hermitian a) x u]
      simp

theorem sum_fin_val (N : ℕ) : (∑ i : Fin N,i.val)=N*(N-1)/2 := by
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ=>j),Finset.sum_range_id]

/-- The exact finite determinant integral over any sigma-finite
one-coordinate measure with integrable tilted monomials. -/
theorem integral_vandermonde_expDet_of_moments (μ : Measure ℝ) [SigmaFinite μ] (a : Fin N→ℝ)
    (hμ : ∀ i : Fin N, ∀ j : Fin N,
      Integrable (fun x : ℝ=>(x:ℂ)^j.val*Complex.exp (Complex.I*(a i:ℂ)*x)) μ) :
    (∫ x : Fin N→ℝ,(Matrix.vandermonde (fun i=>(x i:ℂ))).det *
      (Matrix.of fun i j=>Complex.exp (Complex.I*(a i:ℂ)*(x j:ℂ))).det ∂Measure.pi (fun _ : Fin N=>μ)) =
      (N.factorial:ℂ)*
      (Matrix.of fun i j=>∫ x : ℝ,(x:ℂ)^j.val*Complex.exp (Complex.I*(a i:ℂ)*x) ∂μ).det := by
  let f : Fin N→ℝ→ℂ := fun i x=>Complex.exp (Complex.I*(a i:ℂ)*x)
  let g : Fin N→ℝ→ℂ := fun j x=>(x:ℂ)^j.val
  have hf (i j : Fin N) : Integrable (fun x=>f i x*g j x) μ := by
    simpa [f,g,mul_comm] using hμ i j
  have h (x : Fin N→ℝ) : (Matrix.vandermonde (fun i=>(x i:ℂ))).det *
      (Matrix.of fun i j=>Complex.exp (Complex.I*(a i:ℂ)*(x j:ℂ))).det =
      detEvaluation f x*detEvaluation g x := by
    rw [detEvaluation_powers,detEvaluation,mul_comm]
  simp_rw [h]
  rw [andreief_integral μ f g hf]
  have hm : (Matrix.of fun i j=>∫ x,f i x*g j x ∂μ)=
    Matrix.of (fun i j=>∫ x : ℝ,(x:ℂ)^j.val*Complex.exp ((Complex.I*(a i:ℂ))*x) ∂μ) := by
    ext i j
    simp [f,g,mul_comm]
  rw [hm]

theorem integral_vandermonde_expDet (a : Fin N→ℝ) :
    (∫ x : Fin N→ℝ,(Matrix.vandermonde (fun i=>(x i:ℂ))).det *
      (Matrix.of fun i j=>Complex.exp (Complex.I*(a i:ℂ)*(x j:ℂ))).det ∂standardSpectralBase N) =
      (N.factorial:ℂ)*(Complex.I^(N*(N-1)/2)*(Matrix.vandermonde (fun i=>(a i:ℂ))).det *
        Complex.exp (-(∑ i : Fin N,(a i:ℂ)^2)/2)) := by
  rw [integral_vandermonde_expDet_of_moments standardNormal a
    (fun i j=>integrable_gaussianTiltedMonomial j.val (Complex.I*(a i:ℂ))),
    det_gaussianTiltedMoment,det_vandermonde_scale,prod_pow_eq_pow_sum,sum_fin_val]
  congr 1
  rw [← Complex.exp_sum]
  have hsum : (∑ i : Fin N,(Complex.I*(a i:ℂ))^2/2)=-(∑ i : Fin N,(a i:ℂ)^2)/2 := by
    calc
      _ = ∑ i : Fin N,-((a i:ℂ)^2)/2 := by
        apply sum_congr rfl
        intro i _
        rw [mul_pow,Complex.I_sq]
        ring
      _ = _ := by rw [← sum_div,sum_neg_distrib]
  rw [hsum]
  ring

def orbitalSpectralIntegral (N : ℕ) [NeZero N] (a : Fin N→ℝ) : ℂ :=
  ∫ x : Fin N→ℝ,(vandermondeWeight x:ℂ)*hcizUN Complex.I (realDiagonal a) (realDiagonal x)
    ∂standardSpectralBase N

/-- Convert an evaluated determinant integral to the native orbital
Fourier integral, using denominator-free HCIZ and a simple test tuple.
Only the test Vandermonde is cancelled. -/
theorem vandermondeOrbitalIntegral_of_detIntegral (ν : Measure (Fin N→ℝ)) [NeZero N]
    (a : Fin N→ℝ) (ha : Function.Injective a) (z : ℂ)
    (hdet : (∫ x : Fin N→ℝ,(Matrix.vandermonde (fun i=>(x i:ℂ))).det *
      (Matrix.of fun i j=>Complex.exp (Complex.I*(a i:ℂ)*(x j:ℂ))).det ∂ν)=
      Complex.I^(N*(N-1)/2)*(Matrix.vandermonde (fun i=>(a i:ℂ))).det*z) :
    (∫ x : Fin N→ℝ,(vandermondeWeight x:ℂ)*hcizUN Complex.I (realDiagonal a) (realDiagonal x) ∂ν)=
      (∏ i : Fin N,(i.val.factorial:ℂ))*z := by
  let V := (Matrix.vandermonde (fun i=>(a i:ℂ))).det
  let d := N*(N-1)/2
  let c := ∏ i : Fin N,(i.val.factorial:ℂ)
  have hV : V≠0 := Matrix.det_vandermonde_ne_zero_iff.mpr (Complex.ofReal_injective.comp ha)
  have hI : Complex.I^d*V≠0 := mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero) hV
  apply mul_left_cancel₀ hI
  rw [← integral_const_mul]
  have he (x : Fin N→ℝ) : Complex.I^d*V*((vandermondeWeight x:ℂ)*hcizUN Complex.I (realDiagonal a) (realDiagonal x))=
      c*((Matrix.vandermonde (fun i=>(x i:ℂ))).det *
        (Matrix.of fun i j=>Complex.exp (Complex.I*(a i:ℂ)*(x j:ℂ))).det) := by
    have h := hcizUN_diagonal (N:=N) Complex.I (fun i=>(a i:ℂ)) (fun i=>(x i:ℂ))
    rw [vandermondeWeight_complex]
    change Complex.I^d*V*( (Matrix.vandermonde (fun i=>(x i:ℂ))).det^2 *
      hcizUN Complex.I (realDiagonal a) (realDiagonal x))=_
    change Complex.I^d*V*(Matrix.vandermonde (fun i=>(x i:ℂ))).det*
      hcizUN Complex.I (realDiagonal a) (realDiagonal x)=
        c*(Matrix.of fun i j=>Complex.exp (Complex.I*(a i:ℂ)*(x j:ℂ))).det at h
    calc
      _ = (Matrix.vandermonde (fun i=>(x i:ℂ))).det *
            (Complex.I^d*V*(Matrix.vandermonde (fun i=>(x i:ℂ))).det*
              hcizUN Complex.I (realDiagonal a) (realDiagonal x)) := by ring
      _ = _ := by rw [h]; ring
  simp_rw [he,integral_const_mul]
  rw [hdet]
  ring

/-- The exact unnormalized Fourier transform for a simple test spectrum.
No division by the integration variable's Vandermonde is needed. -/
theorem orbitalSpectralIntegral_simple (N : ℕ) [NeZero N] (a : Fin N→ℝ) (ha : Function.Injective a) :
    orbitalSpectralIntegral N a=(spectralNormalizer N:ℂ)*Complex.exp (-(∑ i : Fin N,(a i:ℂ)^2)/2) := by
  unfold orbitalSpectralIntegral
  have hdet := integral_vandermonde_expDet a
  have hz : (∫ x : Fin N→ℝ,(Matrix.vandermonde (fun i=>(x i:ℂ))).det *
      (Matrix.of fun i j=>Complex.exp (Complex.I*(a i:ℂ)*(x j:ℂ))).det ∂standardSpectralBase N)=
      Complex.I^(N*(N-1)/2)*(Matrix.vandermonde (fun i=>(a i:ℂ))).det*
        ((N.factorial:ℂ)*Complex.exp (-(∑ i : Fin N,(a i:ℂ)^2)/2)) := by rw [hdet]; ring
  rw [vandermondeOrbitalIntegral_of_detIntegral _ a ha _ hz,spectralNormalizer]
  push_cast
  ring

end TruthMines.Core.Probability.GaussianSpectral
