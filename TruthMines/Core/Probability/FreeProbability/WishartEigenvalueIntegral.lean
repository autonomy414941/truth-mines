/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.GammaTiltedMoment
public import TruthMines.Core.Probability.FreeProbability.GUEEigenvalueProbability

/-! # Laguerre spectral weight: gamma moment determinant and reciprocal Vandermonde -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Complex Real Filter Set Finset Matrix
open scoped BigOperators NNReal ENNReal Topology
namespace TruthMines.Core.Probability.GaussianSpectral
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter
local instance (α : ℕ) : IsProbabilityMeasure (gammaBase α) := gammaBase_probability α

abbrev wishartTilt (a : ℝ) : ℂ := (1-(a:ℂ)*I)⁻¹

theorem wishartTilt_ne_zero (a : ℝ) : wishartTilt a≠0 := by
  apply inv_ne_zero
  intro h
  have hr := congrArg Complex.re h
  simp [Complex.mul_re] at hr

theorem gammaTiltedDet {N : ℕ} (α : ℕ) (a : Fin N→ℝ) :
    (Matrix.of fun i j=>∫ x,(x:ℂ)^j.val*Complex.exp ((a i:ℂ)*I*x) ∂gammaBase α).det=
      (∏ j : Fin N,((α+j.val).factorial:ℂ)/α.factorial) *
        (∏ i,wishartTilt (a i)^(α+1)) * (Matrix.vandermonde (fun i=>wishartTilt (a i))).det := by
  let C : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal fun j=>((α+j.val).factorial:ℂ)/α.factorial
  let D : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal fun i=>wishartTilt (a i)^(α+1)
  let V := Matrix.vandermonde (fun i=>wishartTilt (a i))
  have he : (Matrix.of fun i j=>∫ x,(x:ℂ)^j.val*Complex.exp ((a i:ℂ)*I*x) ∂gammaBase α)=D*V*C := by
    ext i j
    change (∫ x,(x:ℂ)^j.val*Complex.exp ((a i:ℂ)*I*x) ∂gammaBase α)=(D*V*C) i j
    rw [gammaBase_tilted_moment,show α+j.val+1=α+1+j.val by omega,pow_add]
    simp [C,D,V,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.vandermonde,wishartTilt,mul_assoc,mul_comm,mul_left_comm]
  rw [he,Matrix.det_mul,Matrix.det_mul]
  change (Matrix.diagonal _).det*V.det*(Matrix.diagonal _).det=_
  rw [Matrix.det_diagonal,Matrix.det_diagonal]
  ring

theorem fin_pair_prod {N : ℕ} (r : Fin N→ℂ) :
    (∏ i : Fin N,∏ j∈Ioi i,r i*r j)=∏ i,r i^(N-1) := by
  have hrev : (∏ i : Fin N,∏ j∈Ioi i,r j)=∏ j : Fin N,r j^j.val := by
    rw [Finset.prod_comm' (t':=univ) (s':=Iio) (by intro i j; simp)]
    simp [Fin.card_Iio]
  simp_rw [prod_mul_distrib,prod_const,hrev,← prod_mul_distrib,← pow_add]
  apply prod_congr rfl
  intro i _
  congr 1
  rw [Fin.card_Ioi]
  omega

theorem fin_pair_const (N : ℕ) (c : ℂ) :
    (∏ i : Fin N,∏ _j∈Ioi i,c)=c^(N*(N-1)/2) := by
  rw [Finset.prod_comm' (t':=univ) (s':=Iio) (by intro i j; simp)]
  simp_rw [prod_const,Fin.card_Iio,Finset.prod_pow_eq_pow_sum,sum_fin_val]

theorem wishartTilt_sub (a b : ℝ) :
    wishartTilt b-wishartTilt a=I*((b:ℂ)-(a:ℂ))*(wishartTilt a*wishartTilt b) := by
  let u : ℂ := 1-(a:ℂ)*I
  let v : ℂ := 1-(b:ℂ)*I
  have hu : u≠0 := by intro h; have hr:=congrArg Complex.re h; simp [u,Complex.mul_re] at hr
  have hv : v≠0 := by intro h; have hr:=congrArg Complex.re h; simp [v,Complex.mul_re] at hr
  have hd : u-v=I*((b:ℂ)-(a:ℂ)) := by unfold u v; ring
  change v⁻¹-u⁻¹=I*((b:ℂ)-(a:ℂ))*(u⁻¹*v⁻¹)
  rw [← hd]
  field_simp [hu,hv]

theorem wishartTilt_vandermonde {N : ℕ} (a : Fin N→ℝ) :
    (Matrix.vandermonde (fun i=>wishartTilt (a i))).det=
      I^(N*(N-1)/2)*(Matrix.vandermonde (fun i=>(a i:ℂ))).det*
        ∏ i,wishartTilt (a i)^(N-1) := by
  rw [Matrix.det_vandermonde,Matrix.det_vandermonde]
  simp only [wishartTilt_sub]
  calc
    _ = (∏ i : Fin N,∏ _j∈Ioi i,I)*
        (∏ i : Fin N,∏ j∈Ioi i,((a j:ℂ)-(a i:ℂ)))*
        (∏ i : Fin N,∏ j∈Ioi i,wishartTilt (a i)*wishartTilt (a j)) := by
      simp_rw [prod_mul_distrib]
    _ = _ := by rw [fin_pair_const,fin_pair_prod]


abbrev wishartSpectralBase (α N : ℕ) : Measure (Fin N→ℝ) :=
  Measure.pi (fun _=>gammaBase α)

def laguerreNormalizer (α N : ℕ) : ℝ :=
  (N.factorial:ℝ)*∏ j : Fin N,(j.val.factorial:ℝ)*((α+j.val).factorial:ℝ)/α.factorial

theorem laguerreNormalizer_pos (α N : ℕ) : 0<laguerreNormalizer α N := by
  unfold laguerreNormalizer
  positivity

theorem wishartWeight_integrable (α N : ℕ) :
    Integrable (@vandermondeWeight N) (wishartSpectralBase α N) :=
  integrable_vandermondeWeight_of_moments N (gammaBase α)
    (fun j=>by simpa using gammaBase_tilted_integrable α j 0)

theorem wishartDetIntegral (α N : ℕ) [NeZero N] (a : Fin N→ℝ) :
    (∫ x : Fin N→ℝ,(Matrix.vandermonde (fun i=>(x i:ℂ))).det *
      (Matrix.of fun i j=>Complex.exp (Complex.I*(a i:ℂ)*(x j:ℂ))).det ∂wishartSpectralBase α N)=
      I^(N*(N-1)/2)*(Matrix.vandermonde (fun i=>(a i:ℂ))).det *
        ((N.factorial:ℂ)*(∏ j : Fin N,((α+j.val).factorial:ℂ)/α.factorial)*
          ∏ i,wishartTilt (a i)^(α+N)) := by
  rw [integral_vandermonde_expDet_of_moments (gammaBase α) a
    (fun i j=>by simpa [mul_comm] using gammaBase_tilted_integrable α j.val (a i)),
    show (fun i j : Fin N=>∫ x,(x:ℂ)^j.val*Complex.exp (I*(a i:ℂ)*x) ∂gammaBase α)=
      (fun i j : Fin N=>∫ x,(x:ℂ)^j.val*Complex.exp ((a i:ℂ)*I*x) ∂gammaBase α) by
      funext i j; rw [mul_comm I (a i:ℂ)], gammaTiltedDet,wishartTilt_vandermonde]
  have h : (∏ i : Fin N,wishartTilt (a i)^(α+1))*(∏ i : Fin N,wishartTilt (a i)^(N-1))=
      ∏ i : Fin N,wishartTilt (a i)^(α+N) := by
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    rw [← pow_add,show α+1+(N-1)=α+N by have := NeZero.pos N; omega]
  rw [show (N.factorial:ℂ)*((∏ j : Fin N,((α+j.val).factorial:ℂ)/α.factorial) *
      (∏ i : Fin N,wishartTilt (a i)^(α+1)) *
      (I^(N*(N-1)/2)*(Matrix.vandermonde (fun i=>(a i:ℂ))).det*
        ∏ i,wishartTilt (a i)^(N-1)))=
      I^(N*(N-1)/2)*(Matrix.vandermonde (fun i=>(a i:ℂ))).det*
        ((N.factorial:ℂ)*(∏ j : Fin N,((α+j.val).factorial:ℂ)/α.factorial)*
        ((∏ i : Fin N,wishartTilt (a i)^(α+1))*(∏ i : Fin N,wishartTilt (a i)^(N-1)))) by ring,h]

def wishartOrbitalIntegral (α N : ℕ) [NeZero N] (a : Fin N→ℝ) : ℂ :=
  ∫ x : Fin N→ℝ,(vandermondeWeight x:ℂ)*hcizUN I (realDiagonal a) (realDiagonal x)
    ∂wishartSpectralBase α N

theorem wishartOrbitalIntegral_simple (α N : ℕ) [NeZero N] (a : Fin N→ℝ) (ha : Function.Injective a) :
    wishartOrbitalIntegral α N a=(laguerreNormalizer α N:ℂ)*(∏ i,wishartTilt (a i)^(α+N)) := by
  unfold wishartOrbitalIntegral
  rw [vandermondeOrbitalIntegral_of_detIntegral _ a ha _ (wishartDetIntegral α N a),
    laguerreNormalizer]
  push_cast
  have h : (∏ i : Fin N,(i.val.factorial:ℂ)*((α+i.val).factorial:ℂ)/α.factorial)=
      (∏ i : Fin N,(i.val.factorial:ℂ))*(∏ i : Fin N,((α+i.val).factorial:ℂ)/α.factorial) := by
    simp_rw [mul_div_assoc,prod_mul_distrib]
  rw [h]
  ring

theorem continuous_wishartTilt : Continuous wishartTilt := by
  apply Continuous.inv₀
  · fun_prop
  · intro a h
    have hr := congrArg Complex.re h
    simp [Complex.mul_re] at hr

/-- Exact orbital characteristic for all test tuples, including collisions. -/
theorem wishartOrbitalIntegral_eq (α N : ℕ) [NeZero N] (a : Fin N→ℝ) :
    wishartOrbitalIntegral α N a=(laguerreNormalizer α N:ℂ)*(∏ i,wishartTilt (a i)^(α+N)) := by
  let F : (Fin N→ℝ)→ℂ := fun a=>(laguerreNormalizer α N:ℂ)*(∏ i,wishartTilt (a i)^(α+N))
  have hF : Continuous F := by
    unfold F
    apply continuous_const.mul
    exact continuous_finsetProd _ (fun i _=>(continuous_wishartTilt.comp (continuous_apply i)).pow _)
  have hC : Continuous (wishartOrbitalIntegral α N) :=
    continuous_vandermondeOrbitalIntegral N (wishartSpectralBase α N) (wishartWeight_integrable α N)
  exact congrFun (Continuous.ext_on (dense_injective_spectral N) hC hF
    (fun a ha=>wishartOrbitalIntegral_simple α N a ha)) a

theorem wishartWeight_integral (α N : ℕ) [NeZero N] :
    (∫ x,vandermondeWeight x ∂wishartSpectralBase α N)=laguerreNormalizer α N := by
  have h := wishartOrbitalIntegral_eq α N (fun _=>0)
  unfold wishartOrbitalIntegral at h
  have hz (x : Fin N→ℝ) : hcizUN I (realDiagonal (fun _=>0)) (realDiagonal x)=1 := by simp [hcizUN,realDiagonal]
  simp_rw [hz,mul_one] at h
  rw [integral_complex_ofReal] at h
  exact Complex.ofReal_injective (by simpa [wishartTilt] using h)

end TruthMines.Core.Probability.GaussianSpectral
