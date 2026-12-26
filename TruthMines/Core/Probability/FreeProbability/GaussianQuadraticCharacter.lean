/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.GUECharacteristic
public import TruthMines.Core.Probability.FreeProbability.GUEEigenvalueIntegral
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.Complex.RealDeriv

/-! # Native complex Gaussian radial and Hermitian quadratic characters -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Complex Real Filter Set Finset Matrix
open scoped BigOperators NNReal ENNReal Topology
namespace TruthMines.Core.Probability.GaussianSpectral
open TruthMines.Core.Probability.ComplexGaussian
open TruthMines.Core.Probability.GaussianWick
open TruthMines.Core.MeasureTheory.GaugeTheory
theorem realHalfGaussianQuadratic (a : ℝ) :
    (∫ x : ℝ,Complex.exp ((a:ℂ)*Complex.I*(x:ℂ)^2) ∂gaussianReal 0 (halfVariance 1 zero_lt_one))=
      (Real.sqrt Real.pi:ℂ)⁻¹*
        ∫ x : ℝ,Complex.exp (-(1-(a:ℂ)*Complex.I)*(x:ℂ)^2) := by
  let v : ℝ≥0 := halfVariance 1 zero_lt_one
  have hv : (v:ℝ)=1/2 := rfl
  have hn : v≠0 := by intro h; simpa [h] using hv
  rw [integral_gaussianReal_eq_integral_smul hn,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [Complex.real_smul,gaussianPDFReal_def,hv]
  norm_num only [show (2:ℝ)*(1/2)=1 by norm_num,mul_one,sub_zero]
  push_cast
  rw [show (2:ℝ)*Real.pi*(1/2)=Real.pi by ring,mul_assoc,← Complex.exp_add]
  congr 1
  ring

theorem complexGaussianRadialCharacter (a : ℝ) :
    (∫ z : ℂ,Complex.exp ((a:ℂ)*Complex.I*(Complex.normSq z:ℂ)) ∂cGaussian 1)=
      (1-(a:ℂ)*Complex.I)⁻¹ := by
  let v : ℝ≥0 := halfVariance 1 zero_lt_one
  let b : ℂ := 1-(a:ℂ)*Complex.I
  have hb : 0<b.re := by simp [b,Complex.mul_re]
  calc
    _=∫ p : ℝ×ℝ,Complex.exp ((a:ℂ)*Complex.I*((p.1:ℂ)^2+(p.2:ℂ)^2))
      ∂Measure.map Complex.measurableEquivRealProd (cGaussian 1) := by
      rw [integral_map_equiv]
      apply integral_congr_ae
      filter_upwards [] with z
      congr 1
      rw [Complex.normSq_apply]
      push_cast
      change (a:ℂ)*I*((z.re:ℂ)*(z.re:ℂ)+(z.im:ℂ)*(z.im:ℂ))=_
      rw [show (Complex.measurableEquivRealProd z).1=z.re by rfl,show (Complex.measurableEquivRealProd z).2=z.im by rfl]
      ring
    _=∫ p : ℝ×ℝ,Complex.exp ((a:ℂ)*Complex.I*(p.1:ℂ)^2)*
        Complex.exp ((a:ℂ)*Complex.I*(p.2:ℂ)^2) ∂(gaussianReal 0 v).prod (gaussianReal 0 v) := by
      rw [cGaussian_realProd zero_lt_one]
      apply integral_congr_ae
      filter_upwards [] with p
      rw [← Complex.exp_add]
      congr 1
      ring
    _=_ := by
      rw [integral_prod_mul (fun x : ℝ=>Complex.exp ((a:ℂ)*Complex.I*(x:ℂ)^2))
          (fun y : ℝ=>Complex.exp ((a:ℂ)*Complex.I*(y:ℂ)^2)),
        realHalfGaussianQuadratic,← pow_two,mul_pow]
      change (Real.sqrt Real.pi:ℂ)⁻¹^2*(∫ x : ℝ,Complex.exp (-b*(x:ℂ)^2))^2=b⁻¹
      rw [inv_pow,← Complex.ofReal_pow,Real.sq_sqrt Real.pi_pos.le,integral_gaussian_sq_complex hb]
      field_simp [Real.pi_ne_zero,show b≠0 from fun h=>by simp [h] at hb]

open TruthMines.Core.Probability.GaussianWick
open TruthMines.Core.MeasureTheory.GaugeTheory

theorem vectorGaussian_character {N : ℕ} (a : Fin N→ℂ) :
    (∫ z,Complex.exp (((a ⬝ᵥ z).re:ℂ)*Complex.I) ∂iidComplexGaussian (Fin N))=
      Complex.exp (-(∑ i,(Complex.normSq (a i):ℂ))/4) := by
  have he (z : Fin N→ℂ) :
      Complex.exp (((a ⬝ᵥ z).re:ℂ)*Complex.I)=∏ i,Complex.exp (((a i*z i).re:ℂ)*Complex.I) := by
    rw [← Complex.exp_sum]
    congr 1
    simp only [dotProduct,Complex.re_sum,Complex.ofReal_sum,sum_mul]
  letI : IsProbabilityMeasure (cGaussian 1) := cGaussian_probability zero_lt_one
  simp_rw [he]
  rw [iidComplexGaussian,integral_fintype_prod_eq_prod (fun i z=>Complex.exp (((a i*z).re:ℂ)*Complex.I))]
  simp_rw [complexStandardGaussian_character,← Complex.exp_sum]
  congr 1
  rw [← sum_neg_distrib,← sum_div]

theorem vectorNorm_row_unitary {N : ℕ} (u : UN N) (a : Fin N→ℂ) :
    (∑ i,Complex.normSq ((a ᵥ* u.val) i))=∑ i,Complex.normSq (a i) := by
  have he (v : Fin N→ℂ) : ((∑ i,Complex.normSq (v i):ℝ):ℂ)=v⬝ᵥstar v := by
    simp only [dotProduct,Complex.ofReal_sum,Pi.star_apply,Complex.star_def,Complex.mul_conj]
  have hu : u.val*u.valᴴ=1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp u.property
  apply Complex.ofReal_injective
  rw [he,he,Matrix.star_vecMul,← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,hu,Matrix.one_mulVec]

def vectorPair (N : ℕ) : (Fin N→ℂ) →ₗ[ℝ] (Fin N→ℂ) →ₗ[ℝ] ℝ where
  toFun z :=
    { toFun a:=(a⬝ᵥz).re
      map_add' a b:=by simp [add_dotProduct,Complex.add_re]
      map_smul' c a:=by simp [smul_dotProduct,Complex.real_smul,Complex.re_ofReal_mul] }
  map_add' z w:=by
    apply LinearMap.ext
    intro a
    change (a⬝ᵥ(z+w)).re=_
    simp [dotProduct_add,Complex.add_re]
  map_smul' c z:=by
    apply LinearMap.ext
    intro a
    change (a⬝ᵥ(c • z)).re=_
    simp [dotProduct_smul,Complex.real_smul,Complex.re_ofReal_mul]

theorem vectorPair_ne_zero {N : ℕ} (z : Fin N→ℂ) (hz : z≠0) : vectorPair N z≠0 := by
  intro h
  obtain ⟨i,hi⟩ : ∃ i,z i≠0 := by
    by_contra! h'
    exact hz (funext h')
  have hc := congrArg (fun L : (Fin N→ℂ)→ₗ[ℝ]ℝ=>L (Pi.single i (star (z i)))) h
  change (Pi.single i (star (z i))⬝ᵥz).re=0 at hc
  rw [single_dotProduct,Complex.star_def,mul_comm,Complex.mul_conj,Complex.ofReal_re] at hc
  exact hi (Complex.normSq_eq_zero.mp hc)

theorem continuous_vectorPair (N : ℕ) :
    Continuous (fun p : (Fin N→ℂ)×(Fin N→ℂ)=>vectorPair N p.1 p.2) := by
  change Continuous (fun p : (Fin N→ℂ)×(Fin N→ℂ)=>(p.2⬝ᵥp.1).re)
  unfold dotProduct
  fun_prop

theorem iidComplexGaussian_unitary {N : ℕ} (u : UN N) :
    Measure.map (fun z : Fin N→ℂ=>u.val *ᵥ z) (iidComplexGaussian (Fin N))=iidComplexGaussian (Fin N) := by
  have hc : Continuous (fun z : Fin N→ℂ=>u.val *ᵥ z) := by
    unfold Matrix.mulVec dotProduct
    fun_prop
  apply MeasureTheory.ext_of_integral_char_eq Real.continuous_probChar Real.probChar_ne_one
    (vectorPair_ne_zero (N:=N)) (continuous_vectorPair N)
  intro a
  change (∫ z,Complex.exp (((a⬝ᵥz).re:ℂ)*I) ∂Measure.map (fun z : Fin N→ℂ=>u.val *ᵥ z)
      (iidComplexGaussian (Fin N)))=(∫ z,Complex.exp (((a⬝ᵥz).re:ℂ)*I) ∂iidComplexGaussian (Fin N))
  rw [integral_map hc.measurable.aemeasurable (by fun_prop)]
  simp_rw [Matrix.dotProduct_mulVec,vectorGaussian_character]
  congr 1
  have h : (∑ i,(Complex.normSq ((a ᵥ* u.val) i):ℂ))=(∑ i,(Complex.normSq (a i):ℂ)) := by
    exact_mod_cast vectorNorm_row_unitary u a
  rw [h]

theorem diagonalQuadratic {N : ℕ} (a : Fin N→ℝ) :
    (∫ z : Fin N→ℂ,Complex.exp (I*(star z⬝ᵥrealDiagonal a *ᵥz))
      ∂iidComplexGaussian (Fin N))=
        ∏ i,(1-(a i:ℂ)*I)⁻¹ := by
  letI : IsProbabilityMeasure (cGaussian 1) := cGaussian_probability zero_lt_one
  have he (z : Fin N→ℂ) :
      Complex.exp (I*(star z⬝ᵥrealDiagonal a *ᵥz))=
        ∏ i,Complex.exp ((a i:ℂ)*I*(Complex.normSq (z i):ℂ)) := by
    rw [← Complex.exp_sum]
    congr 1
    rw [realDiagonal]
    unfold dotProduct
    simp_rw [Matrix.mulVec_diagonal]
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    simp only [Pi.star_apply,Complex.star_def]
    rw [← Complex.mul_conj]
    ring
  simp_rw [he]
  rw [iidComplexGaussian,integral_fintype_prod_eq_prod (fun i z=>Complex.exp ((a i:ℂ)*I*(Complex.normSq z:ℂ)))]
  simp_rw [complexGaussianRadialCharacter]

theorem hermitianQuadratic {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian) :
    (∫ z : Fin N→ℂ,Complex.exp (I*(star z⬝ᵥA *ᵥ z)) ∂iidComplexGaussian (Fin N))=
      ∏ i,(1-(hA.eigenvalues i:ℂ)*I)⁻¹ := by
  let u := hA.eigenvectorUnitary
  let w : UN N := star u
  have hw : w.val=u.valᴴ := rfl
  have ha : A=u.val*realDiagonal hA.eigenvalues*u.valᴴ := hA.spectral_theorem
  have he (z : Fin N→ℂ) :
      (star z⬝ᵥA *ᵥ z)=
        (star (w.val*ᵥz)⬝ᵥrealDiagonal hA.eigenvalues *ᵥ(w.val*ᵥz)) := by
    rw [hw,Matrix.star_mulVec,Matrix.conjTranspose_conjTranspose,
      ← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,← ha]
  simp_rw [he]
  have hc : Continuous (fun z : Fin N→ℂ=>w.val*ᵥz) := by
    unfold Matrix.mulVec dotProduct
    fun_prop
  have hF : Continuous (fun z : Fin N→ℂ=>Complex.exp (I*(star z⬝ᵥrealDiagonal hA.eigenvalues *ᵥz))) := by
    unfold Matrix.mulVec dotProduct
    fun_prop
  rw [← integral_map hc.measurable.aemeasurable hF.aestronglyMeasurable,
    iidComplexGaussian_unitary w,diagonalQuadratic]

end TruthMines.Core.Probability.GaussianSpectral
