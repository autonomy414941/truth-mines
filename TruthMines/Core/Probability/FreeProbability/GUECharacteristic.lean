/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.GUEModel
public import TruthMines.Core.Probability.ComplexGaussian

/-! # The actual Gaussian unitary matrix characteristic function

The native GUE model is the Hermitian symmetrization of independent
complex normals. All real matrix linear characteristics are computed
from the product Gaussian characteristic and the trace pairing.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Equiv Matrix MeasureTheory ProbabilityTheory Complex
open scoped BigOperators NNReal
namespace TruthMines.Core.Probability.GaussianSpectral
open TruthMines.Core.Probability.GaussianWick
open TruthMines.Core.Probability.ComplexGaussian

theorem realGaussian_character (v : ℝ≥0) (b : ℝ) :
    (∫ x : ℝ,Complex.exp ((b*x:ℝ)*Complex.I) ∂gaussianReal 0 v)=
      Complex.exp (-(v:ℂ)*(b:ℂ)^2/2) := by
  have h := complexMGF_id_gaussianReal (μ:=0) (v:=v) ((b:ℂ)*Complex.I)
  unfold complexMGF at h
  simp only [id_eq,Complex.ofReal_zero,mul_zero,zero_add,mul_pow,Complex.I_sq,mul_neg,mul_one] at h
  calc
    _ = ∫ x : ℝ,Complex.exp (((b:ℂ)*Complex.I)*x) ∂gaussianReal 0 v := by
      apply integral_congr_ae
      filter_upwards [] with x
      congr 1
      push_cast
      ring
    _ = _ := by rw [h]; congr 1; ring

theorem complexStandardGaussian_character (a : ℂ) :
    (∫ z : ℂ,Complex.exp ((a*z).re*Complex.I) ∂cGaussian 1)=
      Complex.exp (-(Complex.normSq a:ℂ)/4) := by
  let v : ℝ≥0 := halfVariance 1 zero_lt_one
  have hv : (v:ℂ)=(1:ℂ)/2 := by
    change ((1/2:ℝ):ℂ)=1/2
    norm_num
  calc
    _ = ∫ p : ℝ×ℝ,Complex.exp ((a.re*p.1-a.im*p.2:ℝ)*Complex.I)
        ∂Measure.map Complex.measurableEquivRealProd (cGaussian 1) := by
      rw [integral_map_equiv]
      apply integral_congr_ae
      filter_upwards [] with z
      congr 1
      rw [Complex.mul_re]
      rfl
    _ = ∫ p : ℝ×ℝ,Complex.exp ((a.re*p.1:ℝ)*Complex.I)*
          Complex.exp ((-a.im*p.2:ℝ)*Complex.I) ∂(gaussianReal 0 v).prod (gaussianReal 0 v) := by
      rw [cGaussian_realProd zero_lt_one]
      apply integral_congr_ae
      filter_upwards [] with p
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    _ = _ := by
      rw [integral_prod_mul (fun x : ℝ=>Complex.exp ((a.re*x:ℝ)*Complex.I)) (fun y : ℝ=>Complex.exp ((-a.im*y:ℝ)*Complex.I)),realGaussian_character,realGaussian_character,← Complex.exp_add,hv]
      congr 1
      rw [Complex.normSq_apply]
      push_cast
      ring

def standardGUE (N : ℕ) (z : GUECoordinates PUnit N→ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  fun i j=>((Real.sqrt 2)⁻¹:ℝ)*(z (PUnit.unit,i,j)+star (z (PUnit.unit,j,i)))

theorem standardGUE_eq (N : ℕ) [NeZero N] (z : GUECoordinates PUnit N→ℂ) :
    standardGUE N z=(Real.sqrt N:ℂ) • gueMatrix N z PUnit.unit := by
  ext i j
  change ((Real.sqrt 2)⁻¹:ℝ)*(z (PUnit.unit,i,j)+star (z (PUnit.unit,j,i)))=
    (Real.sqrt N:ℂ)*(gueScale N*(z (PUnit.unit,i,j)+star (z (PUnit.unit,j,i))))
  rw [← mul_assoc]
  congr 1
  unfold gueScale
  rw [← Complex.ofReal_mul]
  congr 1
  rw [Real.sqrt_mul (by norm_num : 0≤(2:ℝ)),mul_inv]
  have h : Real.sqrt (N:ℝ)≠0 := (Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)).ne'
  field_simp

theorem standardGUE_hermitian (N : ℕ) (z : GUECoordinates PUnit N→ℂ) :
    (standardGUE N z).IsHermitian := by
  ext i j
  simp [standardGUE,Matrix.conjTranspose_apply,star_add,star_mul,add_comm,mul_comm]

def standardGUECoeff {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (q : GUECoordinates PUnit N) : ℂ :=
  (Real.sqrt 2:ℂ)*A q.2.2 q.2.1

theorem standardGUE_trace_re {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian)
    (z : GUECoordinates PUnit N→ℂ) :
    (A*standardGUE N z).trace.re=∑ q,(standardGUECoeff A q*z q).re := by
  let u : ℂ := ∑ i : Fin N,∑ j : Fin N,A j i*z (PUnit.unit,i,j)
  have he : (A*standardGUE N z).trace=((Real.sqrt 2)⁻¹:ℝ)*(u+star u) := by
    have hstar : star u=∑ i : Fin N,∑ j : Fin N,A i j*star (z (PUnit.unit,i,j)) := by
      simp only [u,star_sum,star_mul,hA.apply]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring
    rw [hstar]
    change (∑ i : Fin N,∑ j : Fin N,A i j*(((Real.sqrt 2)⁻¹:ℝ)*
      (z (PUnit.unit,j,i)+star (z (PUnit.unit,i,j)))))=_
    have h (i j : Fin N) : A i j*(((Real.sqrt 2)⁻¹:ℝ)*
        (z (PUnit.unit,j,i)+star (z (PUnit.unit,i,j))))=
      ((Real.sqrt 2)⁻¹:ℝ)*(A i j*z (PUnit.unit,j,i)+A i j*star (z (PUnit.unit,i,j))) := by ring
    simp_rw [h,← mul_sum,sum_add_distrib]
    congr 2
    exact sum_comm
  rw [he]
  simp only [Complex.re_ofReal_mul,Complex.add_re,Complex.star_def,Complex.conj_re]
  have hsq : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  have hh : ((Real.sqrt 2)⁻¹)*(u.re+u.re)=Real.sqrt 2*u.re := by
    field_simp
    rw [hsq]
    ring
  rw [hh]
  unfold standardGUECoeff
  simp only [Fintype.sum_prod_type,Fintype.sum_unique,Complex.re_ofReal_mul,mul_assoc,← mul_sum]
  unfold u
  simp [Complex.re_sum]

theorem standardGUECoeff_normSq {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (q : GUECoordinates PUnit N) :
    Complex.normSq (standardGUECoeff A q)=2*Complex.normSq (A q.2.2 q.2.1) := by
  rw [standardGUECoeff,Complex.normSq_mul,Complex.normSq_ofReal,← pow_two,Real.sq_sqrt (by norm_num)]

theorem trace_sq_hermitian {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian) :
    (A*A).trace=∑ i : Fin N,∑ j : Fin N,(Complex.normSq (A j i):ℂ) := by
  change (∑ i : Fin N,∑ j : Fin N,A i j*A j i)=_
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [← hA.apply i j,mul_comm,Complex.star_def,Complex.mul_conj]

/-- Characteristic function of the actual standard (unscaled) Hermitian
Gaussian matrix, tested against an arbitrary Hermitian coefficient. -/
theorem standardGUE_character {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian) :
    (∫ z,Complex.exp (((A*standardGUE N z).trace.re:ℂ)*Complex.I) ∂iidComplexGaussian (GUECoordinates PUnit N))=
      Complex.exp (-(A*A).trace/2) := by
  simp_rw [standardGUE_trace_re A hA,Complex.ofReal_sum,sum_mul,Complex.exp_sum]
  haveI : IsProbabilityMeasure (cGaussian 1) := cGaussian_probability zero_lt_one
  unfold iidComplexGaussian
  rw [integral_fintype_prod_eq_prod (fun q z=>Complex.exp ((standardGUECoeff A q*z).re*Complex.I))]
  simp_rw [complexStandardGaussian_character,← Complex.exp_sum]
  congr 1
  simp_rw [standardGUECoeff_normSq]
  rw [trace_sq_hermitian A hA]
  simp only [Fintype.sum_prod_type,Fintype.sum_unique,Complex.ofReal_mul,Complex.ofReal_ofNat]
  simp_rw [← Finset.sum_div,← Finset.sum_neg_distrib]
  simp_rw [← mul_neg,← mul_sum]
  ring

end TruthMines.Core.Probability.GaussianSpectral
