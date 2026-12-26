/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.HermitianLebesgue

/-! # Exact Weyl integration on complex Hermitian matrices -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Equiv Matrix MeasureTheory ProbabilityTheory Complex
open scoped BigOperators NNReal ENNReal ComplexOrder
namespace TruthMines.Core.Probability.GaussianSpectral

open TruthMines.Core.Probability.ComplexGaussian
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter
open TruthMines.Core.MeasureTheory.GaugeTheory.CompactGraph
variable {N : ℕ}

theorem trace_orbitalDiagonal (x : Fin N→ℝ) (u : UN N) :
    (orbitalDiagonal x u).trace=∑ i,(x i:ℂ) := by
  rw [orbitalDiagonal,Matrix.trace_mul_comm,← Matrix.mul_assoc,← Matrix.star_eq_conjTranspose,
    Matrix.UnitaryGroup.star_mul_self,one_mul,realDiagonal,Matrix.trace_diagonal]

theorem orbitalDiagonal_sq (x : Fin N→ℝ) (u : UN N) :
    orbitalDiagonal x u*orbitalDiagonal x u=orbitalDiagonal (fun i=>(x i)^2) u := by
  unfold orbitalDiagonal
  calc
    _ = u.val*realDiagonal x*(u.valᴴ*u.val)*realDiagonal x*u.valᴴ := by noncomm_ring
    _ = _ := by
      rw [← Matrix.star_eq_conjTranspose,Matrix.UnitaryGroup.star_mul_self,mul_one,Matrix.mul_assoc u.val (realDiagonal x) (realDiagonal x)]
      have he : realDiagonal x*realDiagonal x=realDiagonal (fun i=>(x i)^2) := by
        simp only [realDiagonal,Matrix.diagonal_mul_diagonal,pow_two,Complex.ofReal_mul]
      rw [he]

theorem trace_sq_orbitalDiagonal (x : Fin N→ℝ) (u : UN N) :
    (orbitalDiagonal x u*orbitalDiagonal x u).trace.re=∑ i,(x i)^2 := by
  rw [orbitalDiagonal_sq,trace_orbitalDiagonal,Complex.re_sum]
  simp only [← Complex.ofReal_pow,Complex.ofReal_re]

def spectralVolume (N : ℕ) : Measure (Fin N→ℝ) :=
  volume.withDensity (fun x=>ENNReal.ofReal (vandermondeWeight x))

def orbitalVolume (N : ℕ) [NeZero N] : Measure (Matrix (Fin N) (Fin N) ℂ) :=
  Measure.map (fun p : (Fin N→ℝ)×UN N=>orbitalDiagonal p.1 p.2) ((spectralVolume N).prod (unHaar N))

def spectralGaussianDensity (N : ℕ) (x : Fin N→ℝ) : ℝ :=
  (Real.sqrt (2*Real.pi))⁻¹^N / spectralNormalizer N * Real.exp (-(∑i,(x i)^2)/2)

def orbitalGaussianDensity (N : ℕ) (H : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  (Real.sqrt (2*Real.pi))⁻¹^N / spectralNormalizer N * Real.exp (-(H*H).trace.re/2)

theorem continuous_spectralGaussianDensity (N : ℕ) : Continuous (spectralGaussianDensity N) := by
  unfold spectralGaussianDensity; fun_prop

theorem continuous_orbitalGaussianDensity (N : ℕ) : Continuous (orbitalGaussianDensity N) := by
  unfold orbitalGaussianDensity; fun_prop

theorem spectralGaussianDensity_pos (N : ℕ) (x : Fin N→ℝ) : 0<spectralGaussianDensity N x := by
  unfold spectralGaussianDensity; exact mul_pos (div_pos (by positivity) (spectralNormalizer_pos N)) (Real.exp_pos _)

theorem orbitalGaussianDensity_pos (N : ℕ) (H : Matrix (Fin N) (Fin N) ℂ) :
    0<orbitalGaussianDensity N H := by unfold orbitalGaussianDensity; exact mul_pos (div_pos (by positivity) (spectralNormalizer_pos N)) (Real.exp_pos _)

theorem gueEigenvalueLaw_spectralVolume (N : ℕ) [NeZero N] :
    gueEigenvalueLaw N=(spectralVolume N).withDensity (fun x=>ENNReal.ofReal (spectralGaussianDensity N x)) := by
  have hw : Measurable (fun x : Fin N→ℝ=>ENNReal.ofReal (vandermondeWeight x)) :=
    ENNReal.measurable_ofReal.comp (continuous_vandermondeWeight N).measurable
  have hd : Measurable (fun x : Fin N→ℝ=>ENNReal.ofReal (spectralGaussianDensity N x)) :=
    ENNReal.measurable_ofReal.comp (continuous_spectralGaussianDensity N).measurable
  rw [gueEigenvalueLaw_lebesgue,spectralVolume,← withDensity_mul _ hw hd]
  congr 1
  funext x
  rw [Pi.mul_apply,← ENNReal.ofReal_mul (vandermondeWeight_nonneg x)]
  congr 1
  unfold spectralGaussianDensity
  ring

theorem gueOrbitalLaw_orbitalVolume (N : ℕ) [NeZero N] :
    gueOrbitalLaw N=(orbitalVolume N).withDensity (fun H=>ENNReal.ofReal (orbitalGaussianDensity N H)) := by
  let f : (Fin N→ℝ)×UN N→Matrix (Fin N) (Fin N) ℂ := fun p=>orbitalDiagonal p.1 p.2
  haveI : SigmaFinite (spectralVolume N) := by unfold spectralVolume; infer_instance
  have hd : Measurable (fun x : Fin N→ℝ=>ENNReal.ofReal (spectralGaussianDensity N x)) :=
    ENNReal.measurable_ofReal.comp (continuous_spectralGaussianDensity N).measurable
  rw [gueOrbitalLaw,gueEigenvalueLaw_spectralVolume,prod_withDensity_left hd]
  have h : (fun p : (Fin N→ℝ)×UN N=>ENNReal.ofReal (spectralGaussianDensity N p.1))=
    (fun H=>ENNReal.ofReal (orbitalGaussianDensity N H))∘f := by
    funext p
    simp [f,spectralGaussianDensity,orbitalGaussianDensity,trace_sq_orbitalDiagonal]
  rw [h]
  have hp : MeasurePreserving f ((spectralVolume N).prod (unHaar N)) (orbitalVolume N) :=
    ⟨(continuous_orbitalDiagonal N).measurable,rfl⟩
  exact (measurePreserving_withDensity_pullback hp
    (ENNReal.measurable_ofReal.comp (continuous_orbitalGaussianDensity N).measurable)).map_eq

def hermitianWeylFactor (N : ℕ) : ℝ := Real.pi^(N*(N-1)/2)/spectralNormalizer N

theorem hermitianWeylFactor_pos (N : ℕ) : 0<hermitianWeylFactor N := by
  unfold hermitianWeylFactor; exact div_pos (by positivity) (spectralNormalizer_pos N)

theorem hermitianWeylFactor_density (N : ℕ) (H : Matrix (Fin N) (Fin N) ℂ) :
    orbitalGaussianDensity N H=hermitianWeylFactor N*hermitianGaussianDensity N H := by
  unfold orbitalGaussianDensity hermitianWeylFactor hermitianGaussianDensity
  have hp : Real.pi^(N*(N-1)/2)*Real.pi⁻¹^(N*(N-1)/2)=1 := by rw [← mul_pow,mul_inv_cancel₀ Real.pi_ne_zero,one_pow]
  calc
    _ = (Real.sqrt (2*Real.pi))⁻¹^N / spectralNormalizer N * Real.exp (-(H*H).trace.re/2)*
        (Real.pi^(N*(N-1)/2)*Real.pi⁻¹^(N*(N-1)/2)) := by rw [hp,mul_one]
    _ = _ := by ring

/-- Weyl integration formula for actual Hermitian Lebesgue volume in
independent diagonal, real and imaginary upper entries. -/
theorem hermitianVolume_orbitalVolume (N : ℕ) [NeZero N] :
    hermitianVolume N=ENNReal.ofReal (hermitianWeylFactor N) • orbitalVolume N := by
  let dH : Matrix (Fin N) (Fin N) ℂ→ℝ≥0∞ := fun H=>ENNReal.ofReal (hermitianGaussianDensity N H)
  let dO : Matrix (Fin N) (Fin N) ℂ→ℝ≥0∞ := fun H=>ENNReal.ofReal (orbitalGaussianDensity N H)
  have hH : Measurable dH := ENNReal.measurable_ofReal.comp (continuous_hermitianGaussianDensity N).measurable
  have hInv : Measurable (fun H=>(dH H)⁻¹) := hH.inv
  have hO : Measurable dO := ENNReal.measurable_ofReal.comp (continuous_orbitalGaussianDensity N).measurable
  have hn (H : Matrix (Fin N) (Fin N) ℂ) : dH H≠0 := ENNReal.ofReal_ne_zero_iff.mpr (hermitianGaussianDensity_pos N H)
  have ht (H : Matrix (Fin N) (Fin N) ℂ) : dH H≠⊤ := ENNReal.ofReal_ne_top
  calc
    _ = (standardGUELaw N).withDensity (fun H=>(dH H)⁻¹) := hermitianVolume_inverseDensity N
    _ = ((orbitalVolume N).withDensity dO).withDensity (fun H=>(dH H)⁻¹) := by
      rw [standardGUE_orbital_law,gueOrbitalLaw_orbitalVolume]
    _ = _ := by
      rw [← withDensity_mul _ hO hInv]
      have he : dO*(fun H=>(dH H)⁻¹)=(fun _=>ENNReal.ofReal (hermitianWeylFactor N)) := by
        funext H
        change ENNReal.ofReal (orbitalGaussianDensity N H)*(dH H)⁻¹=_
        rw [hermitianWeylFactor_density,ENNReal.ofReal_mul (hermitianWeylFactor_pos N).le]
        change ENNReal.ofReal (hermitianWeylFactor N)*dH H*(dH H)⁻¹=_
        rw [mul_assoc,ENNReal.mul_inv_cancel (hn H) (ht H),mul_one]
      rw [he,withDensity_const]
theorem hermitianWeyl_lintegral (N : ℕ) [NeZero N] (f : Matrix (Fin N) (Fin N) ℂ→ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ H,f H ∂hermitianVolume N)=ENNReal.ofReal (hermitianWeylFactor N) *
      ∫⁻ x : Fin N→ℝ,ENNReal.ofReal (vandermondeWeight x) *
        (∫⁻ u : UN N,f (orbitalDiagonal x u) ∂unHaar N) := by
  haveI : SigmaFinite (spectralVolume N) := by unfold spectralVolume; infer_instance
  have hmap : Measurable (fun p : (Fin N→ℝ)×UN N=>orbitalDiagonal p.1 p.2) :=
    (continuous_orbitalDiagonal N).measurable
  rw [hermitianVolume_orbitalVolume,lintegral_smul_measure,orbitalVolume,lintegral_map hf hmap]
  have hm : Measurable (fun p : (Fin N→ℝ)×UN N=>f (orbitalDiagonal p.1 p.2)) := hf.comp hmap
  rw [lintegral_prod _ hm.aemeasurable,smul_eq_mul]
  congr 1
  have hw : Measurable (fun x : Fin N→ℝ=>ENNReal.ofReal (vandermondeWeight x)) :=
    ENNReal.measurable_ofReal.comp (continuous_vandermondeWeight N).measurable
  have hi : Measurable (fun x : Fin N→ℝ=>∫⁻ u : UN N,f (orbitalDiagonal x u) ∂unHaar N) :=
    Measurable.lintegral_prod_right hm
  rw [spectralVolume,lintegral_withDensity_eq_lintegral_mul _ hw hi]
  rfl

end TruthMines.Core.Probability.GaussianSpectral
