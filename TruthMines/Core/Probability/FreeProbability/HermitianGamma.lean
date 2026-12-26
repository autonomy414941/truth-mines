/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.LaguerreGammaIntegral
public import TruthMines.Core.Probability.FreeProbability.WishartOrbitalLaw
public import Mathlib.Analysis.Matrix.Order

/-! # Complex matrix gamma integral and Wishart matrix density -/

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

theorem measurableSet_posDef (N : ℕ) : MeasurableSet {H : Matrix (Fin N) (Fin N) ℂ | H.PosDef} := by
  have hp : IsClosed {H : Matrix (Fin N) (Fin N) ℂ | H.PosSemidef} :=
    Matrix.posSemidef_is_closed
  have he : {H : Matrix (Fin N) (Fin N) ℂ | H.PosDef}=
    {H | H.PosSemidef} ∩ {H | H.det≠0} := by
      ext H
      constructor
      · intro h
        exact ⟨h.posSemidef,h.posSemidef.posDef_iff_det_ne_zero.mp h⟩
      · exact fun h=>h.1.posDef_iff_det_ne_zero.mpr h.2
  rw [he]
  exact hp.measurableSet.inter (isOpen_ne_fun (by fun_prop) continuous_const).measurableSet

theorem orbitalDiagonal_posDef_iff (x : Fin N→ℝ) (u : UN N) :
    (orbitalDiagonal x u).PosDef ↔ ∀ i,0<x i := by
  have hu : IsUnit u.val := Unitary.isUnit_coe
  rw [orbitalDiagonal,← Matrix.star_eq_conjTranspose,hu.posDef_star_right_conjugate_iff,
    realDiagonal,Matrix.posDef_diagonal_iff]
  simp [Complex.pos_iff]

theorem det_orbitalDiagonal (x : Fin N→ℝ) (u : UN N) :
    (orbitalDiagonal x u).det=((∏ i,x i:ℝ):ℂ) := by
  have h : u.val.det*u.valᴴ.det=1 := by
    rw [← Matrix.det_mul,← Matrix.star_eq_conjTranspose,Unitary.mul_star_self_of_mem u.prop,Matrix.det_one]
  unfold orbitalDiagonal
  rw [Matrix.det_mul,Matrix.det_mul,mul_comm u.val.det,mul_assoc,h,mul_one,realDiagonal,Matrix.det_diagonal,Complex.ofReal_prod]

/-- Complex matrix gamma weight with standard shape a+N−1;
the full standard shape range is a>0. It vanishes off the positive
definite Hermitian cone. -/
def gammaMatrixWeight (a : ℝ) (H : Matrix (Fin N) (Fin N) ℂ) : ℝ := by
  classical
  exact if H.PosDef then H.det.re^(a-1)*Real.exp (-H.trace.re) else 0

theorem measurable_gammaMatrixWeight (a : ℝ) : Measurable (gammaMatrixWeight (N:=N) a) := by
  unfold gammaMatrixWeight
  exact Measurable.ite (measurableSet_posDef N) (by fun_prop) measurable_const
theorem gammaMatrixWeight_orbital (a : ℝ) (x : Fin N→ℝ) (u : UN N) :
    gammaMatrixWeight a (orbitalDiagonal x u)=gammaSpectralWeight a x := by
  classical
  unfold gammaMatrixWeight gammaSpectralWeight
  rw [orbitalDiagonal_posDef_iff]
  by_cases hx : ∀ i,0<x i
  · rw [if_pos hx,if_pos hx,det_orbitalDiagonal,Complex.ofReal_re,trace_orbitalDiagonal,Complex.re_sum]
    simp only [Complex.ofReal_re]
    rw [Real.finsetProd_rpow univ x (fun i _=>(hx i).le)]
  · simp [hx]
/-- Complex multivariate Gamma constant in the independent-entry
Lebesgue normalization, with standard shape a+N−1. -/
def gammaMatrixNormalizer (a : ℝ) (N : ℕ) : ℝ :=
  Real.pi^(N*(N-1)/2)*∏ j : Fin N,Real.Gamma (a+j.val)

theorem gammaMatrixNormalizer_pos (a : ℝ) (ha : 0<a) (N : ℕ) : 0<gammaMatrixNormalizer a N := by
  unfold gammaMatrixNormalizer
  exact mul_pos (pow_pos Real.pi_pos _) (prod_pos (fun j _=>Real.Gamma_pos_of_pos (by positivity)))

def gammaMatrixUnnormalizedLaw (a : ℝ) (N : ℕ) : Measure (Matrix (Fin N) (Fin N) ℂ) :=
  (hermitianVolume N).withDensity (fun H=>ENNReal.ofReal (gammaMatrixWeight a H))

theorem gammaMatrixUnnormalizedLaw_orbital (a : ℝ) (N : ℕ) [NeZero N] :
    gammaMatrixUnnormalizedLaw a N=ENNReal.ofReal (hermitianWeylFactor N) •
      Measure.map (fun p : (Fin N→ℝ)×UN N=>orbitalDiagonal p.1 p.2)
        (((spectralVolume N).withDensity (fun x=>ENNReal.ofReal (gammaSpectralWeight a x))).prod (unHaar N)) := by
  let f : (Fin N→ℝ)×UN N→Matrix (Fin N) (Fin N) ℂ := fun p=>orbitalDiagonal p.1 p.2
  let g : Matrix (Fin N) (Fin N) ℂ→ℝ≥0∞ := fun H=>ENNReal.ofReal (gammaMatrixWeight a H)
  have hg : Measurable g := ENNReal.measurable_ofReal.comp (measurable_gammaMatrixWeight a)
  have hs : Measurable (fun x : Fin N→ℝ=>ENNReal.ofReal (gammaSpectralWeight a x)) :=
    ENNReal.measurable_ofReal.comp (measurable_gammaSpectralWeight a)
  haveI : SigmaFinite (spectralVolume N) := by unfold spectralVolume; infer_instance
  have hp : MeasurePreserving f ((spectralVolume N).prod (unHaar N)) (orbitalVolume N) :=
    ⟨(continuous_orbitalDiagonal N).measurable,rfl⟩
  unfold gammaMatrixUnnormalizedLaw
  rw [hermitianVolume_orbitalVolume,withDensity_smul_measure]
  change ENNReal.ofReal (hermitianWeylFactor N) • (orbitalVolume N).withDensity g=_
  rw [← (measurePreserving_withDensity_pullback hp hg).map_eq,prod_withDensity_left hs]
  have he : g∘f=(fun p : (Fin N→ℝ)×UN N=>ENNReal.ofReal (gammaSpectralWeight a p.1)) := by
    funext p
    simp [f,g,gammaMatrixWeight_orbital]
  rw [he]
theorem gammaMatrixUnnormalizedLaw_mass (a : ℝ) (ha : 0<a) (N : ℕ) [NeZero N] :
    gammaMatrixUnnormalizedLaw a N Set.univ=ENNReal.ofReal (gammaMatrixNormalizer a N) := by
  rw [gammaMatrixUnnormalizedLaw_orbital,Measure.smul_apply,Measure.map_apply (continuous_orbitalDiagonal N).measurable MeasurableSet.univ,
    Set.preimage_univ,← Set.univ_prod_univ,Measure.prod_prod,(measure_univ (μ:=unHaar N)),mul_one,spectralVolume_gammaWeight a ha N,Measure.smul_apply,
    gammaSpectralBaseReal_weight_mass a ha N]
  simp only [smul_eq_mul]
  rw [← ENNReal.ofReal_mul (pow_nonneg (Real.Gamma_pos_of_pos ha).le _),
    ← ENNReal.ofReal_mul (hermitianWeylFactor_pos N).le]
  congr 1
  unfold hermitianWeylFactor gammaMatrixNormalizer
  simp only [prod_div_distrib,prod_const,card_univ,Fintype.card_fin]
  field_simp [(spectralNormalizer_pos N).ne',(Real.Gamma_pos_of_pos ha).ne']

/-- The complex multivariate gamma integral over independent Hermitian
coordinates, for the entire standard shape range a+N−1>N−1. -/
theorem hermitianGamma_lintegral (a : ℝ) (ha : 0<a) (N : ℕ) [NeZero N] :
    (∫⁻ H,ENNReal.ofReal (gammaMatrixWeight a H) ∂hermitianVolume N)=
      ENNReal.ofReal (gammaMatrixNormalizer a N) := by
  rw [← setLIntegral_univ,← withDensity_apply _ MeasurableSet.univ]
  exact gammaMatrixUnnormalizedLaw_mass a ha N

def gammaMatrixLaw (a : ℝ) (N : ℕ) : Measure (Matrix (Fin N) (Fin N) ℂ) :=
  (ENNReal.ofReal (gammaMatrixNormalizer a N))⁻¹ • gammaMatrixUnnormalizedLaw a N

theorem gammaMatrixLaw_probability (a : ℝ) (ha : 0<a) (N : ℕ) [NeZero N] :
    IsProbabilityMeasure (gammaMatrixLaw a N) := by
  refine ⟨?_⟩
  rw [gammaMatrixLaw,Measure.smul_apply,gammaMatrixUnnormalizedLaw_mass a ha N,smul_eq_mul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr (gammaMatrixNormalizer_pos a ha N)) ENNReal.ofReal_ne_top]

theorem gammaMatrixLaw_density (a : ℝ) (ha : 0<a) (N : ℕ) :
    gammaMatrixLaw a N=(hermitianVolume N).withDensity (fun H=>ENNReal.ofReal (gammaMatrixWeight a H/gammaMatrixNormalizer a N)) := by
  unfold gammaMatrixLaw gammaMatrixUnnormalizedLaw
  have hm : Measurable (fun H : Matrix (Fin N) (Fin N) ℂ=>ENNReal.ofReal (gammaMatrixWeight a H)) :=
    ENNReal.measurable_ofReal.comp (measurable_gammaMatrixWeight a)
  rw [← withDensity_smul _ hm]
  congr 1
  funext H
  rw [Pi.smul_apply,smul_eq_mul,← ENNReal.ofReal_inv_of_pos (gammaMatrixNormalizer_pos a ha N),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (gammaMatrixNormalizer_pos a ha N).le)]
  congr 1
  ring
theorem gammaMatrixUnnormalizedLaw_wishart (α N : ℕ) [NeZero N] :
    gammaMatrixUnnormalizedLaw ((α:ℝ)+1) N=
      ENNReal.ofReal (gammaMatrixNormalizer ((α:ℝ)+1) N) • standardWishartLaw N (α+N) := by
  rw [gammaMatrixUnnormalizedLaw_orbital,spectralVolume_gammaWeight _ (by positivity),
    gammaBase_weight_laguerre,smul_smul,Measure.prod_smul_left,
    Measure.map_smul _ (continuous_orbitalDiagonal N).measurable.aemeasurable,smul_smul]
  change _ • laguerreOrbitalLaw α N=_
  rw [← standardWishart_orbital_law]
  haveI := standardWishartLaw_probability N (α+N)
  have hmass := gammaMatrixUnnormalizedLaw_mass ((α:ℝ)+1) (by positivity) N
  rw [gammaMatrixUnnormalizedLaw_orbital,spectralVolume_gammaWeight _ (by positivity),
    gammaBase_weight_laguerre,smul_smul,Measure.prod_smul_left,
    Measure.map_smul _ (continuous_orbitalDiagonal N).measurable.aemeasurable,smul_smul] at hmass
  change (_ • laguerreOrbitalLaw α N) Set.univ=_ at hmass
  rw [← standardWishart_orbital_law,Measure.smul_apply,measure_univ,smul_eq_mul,mul_one] at hmass
  rw [hmass]

/-- Literal matrix-variate complex Wishart density relative to
Hermitian Lebesgue volume, all full-rank rectangular dimensions. -/
theorem standardWishartLaw_gammaMatrixLaw (α N : ℕ) [NeZero N] :
    standardWishartLaw N (α+N)=gammaMatrixLaw ((α:ℝ)+1) N := by
  rw [gammaMatrixLaw,gammaMatrixUnnormalizedLaw_wishart,smul_smul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr (gammaMatrixNormalizer_pos _ (by positivity) N)) ENNReal.ofReal_ne_top,one_smul]

theorem standardWishartLaw_hermitianLebesgue (α N : ℕ) [NeZero N] :
    standardWishartLaw N (α+N)=(hermitianVolume N).withDensity
      (fun H=>ENNReal.ofReal (gammaMatrixWeight ((α:ℝ)+1) H/gammaMatrixNormalizer ((α:ℝ)+1) N)) := by
  rw [standardWishartLaw_gammaMatrixLaw,gammaMatrixLaw_density _ (by positivity)]

theorem gammaMatrixWeight_nonneg (a : ℝ) (H : Matrix (Fin N) (Fin N) ℂ) :
    0≤gammaMatrixWeight a H := by
  classical
  unfold gammaMatrixWeight
  split_ifs with h
  · exact mul_nonneg (Real.rpow_nonneg (Complex.pos_iff.mp h.det_pos).1.le _) (Real.exp_pos _).le
  · exact le_rfl

theorem hermitianGamma_integrable (a : ℝ) (ha : 0<a) (N : ℕ) [NeZero N] :
    Integrable (gammaMatrixWeight (N:=N) a) (hermitianVolume N) := by
  refine ⟨(measurable_gammaMatrixWeight a).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have h : (fun H : Matrix (Fin N) (Fin N) ℂ=>ENNReal.ofReal ‖gammaMatrixWeight a H‖)=
    (fun H=>ENNReal.ofReal (gammaMatrixWeight a H)) := by funext H; rw [Real.norm_of_nonneg (gammaMatrixWeight_nonneg a H)]
  rw [h,hermitianGamma_lintegral a ha N]
  exact ENNReal.ofReal_lt_top

theorem hermitianGamma_integral (a : ℝ) (ha : 0<a) (N : ℕ) [NeZero N] :
    (∫ H,gammaMatrixWeight a H ∂hermitianVolume N)=gammaMatrixNormalizer a N := by
  have h := hermitianGamma_lintegral a ha N
  rw [← ofReal_integral_eq_lintegral_ofReal (hermitianGamma_integrable a ha N)
    (Filter.Eventually.of_forall (gammaMatrixWeight_nonneg a))] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (gammaMatrixWeight_nonneg a))
    (gammaMatrixNormalizer_pos a ha N).le).mp h
theorem gammaMatrixLaw_ae_posDef (a : ℝ) (ha : 0<a) (N : ℕ) :
    ∀ᵐ H ∂gammaMatrixLaw a N,H.PosDef := by
  have hs : MeasurableSet {H : Matrix (Fin N) (Fin N) ℂ | ¬H.PosDef} := (measurableSet_posDef N).compl
  rw [ae_iff,gammaMatrixLaw_density a ha N,withDensity_apply _ hs]
  have he : (fun H : Matrix (Fin N) (Fin N) ℂ=>ENNReal.ofReal (gammaMatrixWeight a H/gammaMatrixNormalizer a N))
      =ᵐ[(hermitianVolume N).restrict {H|¬H.PosDef}] fun _=>0 := by
    filter_upwards [ae_restrict_mem hs] with H h
    simp [gammaMatrixWeight,show ¬H.PosDef from h]
  rw [lintegral_congr_ae he,lintegral_zero]

end TruthMines.Core.Probability.GaussianSpectral
