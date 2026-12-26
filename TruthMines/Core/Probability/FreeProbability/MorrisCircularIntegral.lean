/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.MorrisIntegral

/-! # Morris and Dyson circular beta integrals

The product probability Haar measure on the actual unit circle is
transported by the scalar Cayley map to the multiple Cauchy integral.
This gives the exact Gamma product at every positive real interaction
β=2α and real symmetric charge s>-1/2, including the full positive-beta
Dyson normalization with s=0.

Reference: P. J. Forrester and S. O. Warnaar, *The importance of the
Selberg integral*, Bull. Amer. Math. Soc. 45 (2008), equations (1.12),
(1.17)-(1.19). The asymmetric complex-charge extension is not asserted.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Finset Matrix Real Complex
open scoped ENNReal NNReal
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.UnitaryWeylIntegration
open TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble
namespace TruthMines.Core.Probability.GaussianSpectral

/-- Standard circular weight |Δ(z)|^(2α) ∏ |1+zᵢ|^(2s).
For negative s its values on zᵢ=-1 are assigned by real rpow's
zero convention; that Haar-null exceptional set does not affect the law. -/
def morrisCircularWeight {n : ℕ} (α s : ℝ) (z : FullTorus n) : ℝ :=
  (∏ i,(Complex.normSq (1+un1Entry (z i)))^s)*
    (Complex.normSq (Matrix.vandermonde (fun i=>un1Entry (z i))).det)^α

theorem morrisCircularWeight_nonneg {n : ℕ} (α s : ℝ) (z : FullTorus n) :
    0≤morrisCircularWeight α s z :=
  mul_nonneg (Finset.prod_nonneg fun i _=>Real.rpow_nonneg (Complex.normSq_nonneg _) _)
    (Real.rpow_nonneg (Complex.normSq_nonneg _) _)

attribute [local fun_prop] continuous_un1Entry
@[fun_prop]
theorem measurable_morrisCircularWeight {n : ℕ} (α s : ℝ) :
    Measurable (morrisCircularWeight (n:=n) α s) := by
  unfold morrisCircularWeight
  simp_rw [Complex.normSq_eq_norm_sq,Matrix.det_vandermonde]
  fun_prop

private theorem scalarCayley_normSq_one_add (x : ℝ) :
    Complex.normSq (1+un1Entry (scalarCayleyChart x))=4/(1+x^2) := by
  rw [scalarCayleyChart_entry_tilt,show 1+(2*wishartTilt x-1)=2*wishartTilt x by ring,
    map_mul,wishartTilt_normSq]
  norm_num [Complex.normSq_apply,div_eq_mul_inv]

private theorem radial_pos {n : ℕ} (x : Fin n→ℝ) : 0<radialProduct x := by
  unfold radialProduct;positivity

private theorem cayley_normSq_vandermonde {n : ℕ} (x : Fin n→ℝ) :
    Complex.normSq (Matrix.vandermonde (fun i=>un1Entry (cayleyTorus x i))).det=
      (4:ℝ)^(n*(n-1)/2)*dixonVandermonde x^2*(radialProduct x)⁻¹^(n-1) := by
  have hd := cayleyTorus_cueDensity x
  unfold cueDensity vandermondeWeight at hd
  rw [← Complex.normSq_eq_norm_sq] at hd
  have hn : (n.factorial:ℝ)≠0 := by exact_mod_cast Nat.factorial_ne_zero n
  have h := congrArg (fun r : ℝ=>r*(n.factorial:ℝ)) hd
  simp only [div_mul_cancel₀ _ hn] at h
  rw [h,Finset.prod_pow,Finset.prod_inv_distrib,dixonVandermonde,sq_abs]
  rfl

private theorem cayley_charge {n : ℕ} (s : ℝ) (x : Fin n→ℝ) :
    (∏ i,Complex.normSq (1+un1Entry (cayleyTorus x i))^s)=
      (2:ℝ)^(2*s*(n:ℝ))*radialProduct x^(-s) := by
  simp_rw [cayleyTorus,scalarCayley_normSq_one_add]
  rw [Real.finsetProd_rpow _ _ (fun i _=>by positivity) _,Finset.prod_div_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  change ((4:ℝ)^n/radialProduct x)^s=_
  rw [Real.div_rpow (by positivity) (radial_pos x).le,div_eq_mul_inv,
    ← Real.rpow_neg (radial_pos x).le]
  congr 1
  calc
    ((4:ℝ)^n)^s=(4:ℝ)^((n:ℝ)*s) := by
      rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num : 0≤(4:ℝ))]
    _=(2:ℝ)^(2*s*(n:ℝ)) := by
      rw [show (4:ℝ)=(2:ℝ)^(2:ℝ) by norm_num,← Real.rpow_mul (by norm_num : 0≤(2:ℝ))]
      congr 1;ring

private theorem cayley_interaction {n : ℕ} (hn : 0<n) (α : ℝ) (x : Fin n→ℝ) :
    (Complex.normSq (Matrix.vandermonde (fun i=>un1Entry (cayleyTorus x i))).det)^α=
      (2:ℝ)^(α*(n:ℝ)*((n:ℝ)-1))*dixonVandermonde x^(2*α)*
        radialProduct x^(-((n:ℝ)-1)*α) := by
  have hΔ : 0≤dixonVandermonde x := abs_nonneg _
  rw [cayley_normSq_vandermonde,Real.mul_rpow (mul_nonneg (by positivity) (sq_nonneg _))
    (pow_nonneg (inv_nonneg.mpr (radial_pos x).le) _),
    Real.mul_rpow (by positivity) (sq_nonneg _),
    ← Real.rpow_natCast (dixonVandermonde x) 2,← Real.rpow_mul hΔ]
  have hN : ((n-1:ℕ):ℝ)=(n:ℝ)-1 := by rw [Nat.cast_sub (show 1≤n by omega),Nat.cast_one]
  have hEven : Even (n*(n-1)) := Nat.even_mul_pred_self n
  have hhalf : 2*(n*(n-1)/2)=n*(n-1) := by
    obtain ⟨k,hk⟩ := hEven
    omega
  have hhalfR : (2:ℝ)*((n*(n-1)/2:ℕ):ℝ)=(n:ℝ)*((n:ℝ)-1) := by
    have h := congrArg (fun k : ℕ=>(k:ℝ)) hhalf
    push_cast [Nat.cast_sub (show 1≤n by omega)] at h
    exact h
  rw [← Real.rpow_natCast (4:ℝ),← Real.rpow_mul (by norm_num : 0≤(4:ℝ)),
    show (4:ℝ)=(2:ℝ)^(2:ℝ) by norm_num,
    ← Real.rpow_mul (by norm_num : 0≤(2:ℝ)),
    show (2:ℝ)*(((n*(n-1)/2:ℕ):ℝ)*α)=α*(n:ℝ)*((n:ℝ)-1) by rw [← mul_assoc,hhalfR];ring,
    ← Real.rpow_natCast (radialProduct x)⁻¹,← Real.rpow_mul (inv_nonneg.mpr (radial_pos x).le),
    Real.inv_rpow (radial_pos x).le,← Real.rpow_neg (radial_pos x).le,hN]
  congr 1
  congr 1
  ring

private theorem cauchyProduct_density {n : ℕ} (x : Fin n→ℝ) :
    (∏ i,cauchyPDF 0 1 (x i))=ENNReal.ofReal ((Real.pi^n)⁻¹*(radialProduct x)⁻¹) := by
  simp_rw [cauchyPDF_standard]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _=>by positivity)]
  congr 1
  simp only [mul_inv,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    Finset.prod_inv_distrib,inv_pow,radialProduct]

private theorem cayley_morris_density {n : ℕ} (hn : 0<n) (α s : ℝ) (x : Fin n→ℝ) :
    (∏ i,cauchyPDF 0 1 (x i))*ENNReal.ofReal (morrisCircularWeight α s (cayleyTorus x))=
      ENNReal.ofReal ((2:ℝ)^(2*s*(n:ℝ)+α*(n:ℝ)*((n:ℝ)-1))/Real.pi^n)*
        ENNReal.ofReal (cauchyBetaWeight α (1+s+((n:ℝ)-1)*α) x) := by
  rw [cauchyProduct_density,← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr (pow_nonneg Real.pi_pos.le _))
    (inv_nonneg.mpr (radial_pos x).le)),← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold morrisCircularWeight cauchyBetaWeight
  rw [cayley_charge,cayley_interaction hn,Real.rpow_add (by norm_num : 0<(2:ℝ)),
    ← Real.rpow_neg_one (radialProduct x),show -(1+s+((n:ℝ)-1)*α)=(-1)+(-s)+(-((n:ℝ)-1)*α) by ring,
    Real.rpow_add (radial_pos x),Real.rpow_add (radial_pos x)]
  ring

/-- The symmetric real-charge Morris integral on the full native
circle torus with probability Haar. -/
theorem morris_circular_lintegral (α s : ℝ) (hα : 0<α) (hs : -1/2<s) (n : ℕ) :
    (∫⁻ z : FullTorus n,ENNReal.ofReal (morrisCircularWeight α s z) ∂fullHaar n)=
      ENNReal.ofReal (morrisGammaProduct α s n) := by
  cases n with
  | zero =>
    simp [morrisCircularWeight,morrisGammaProduct,fullHaar,Measure.pi_univ]
  | succ n =>
    have hm : Measurable (fun z : FullTorus (n+1)=>ENNReal.ofReal (morrisCircularWeight α s z)) :=
      ENNReal.measurable_ofReal.comp (measurable_morrisCircularWeight α s)
    have hc := cayleyTorus_measurePreserving (N:=n+1)
    rw [← hc.map_eq,lintegral_map hm hc.measurable,cauchySpectralBase_lebesgue]
    have hdens : Measurable (fun x : Fin (n+1)→ℝ=>∏ i,cauchyPDF 0 1 (x i)) :=
      measurable_prod _ fun i _=>(measurable_cauchyPDF _ _).comp (measurable_pi_apply i)
    have hcomp : Measurable (fun x : Fin (n+1)→ℝ=>ENNReal.ofReal (morrisCircularWeight α s (cayleyTorus x))) :=
      hm.comp hc.measurable
    rw [lintegral_withDensity_eq_lintegral_mul _ hdens hcomp]
    change (∫⁻ x : Fin (n+1)→ℝ,(∏ i,cauchyPDF 0 1 (x i))*
      ENNReal.ofReal (morrisCircularWeight α s (cayleyTorus x)))=_
    simp_rw [cayley_morris_density (Nat.succ_pos n) α s]
    rw [lintegral_const_mul'' _ (by fun_prop),cauchyBeta_lintegral α s hα hs,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    unfold cauchyBetaNormalizer
    rw [show -2*s*((n+1:ℕ):ℝ)-α*((n+1:ℕ):ℝ)*(((n+1:ℕ):ℝ)-1)=
      -(2*s*((n+1:ℕ):ℝ)+α*((n+1:ℕ):ℝ)*(((n+1:ℕ):ℝ)-1)) by ring,
      Real.rpow_neg (by norm_num : 0≤(2:ℝ))]
    field_simp [(Real.pi_pos.ne'),(Real.rpow_pos_of_pos (by norm_num : 0<(2:ℝ)) _).ne']

/-- The whole positive-real-β Dyson integral (zero circular charge). -/
theorem dyson_circular_lintegral (α : ℝ) (hα : 0<α) (n : ℕ) :
    (∫⁻ z : FullTorus n,ENNReal.ofReal ((Complex.normSq
      (Matrix.vandermonde (fun i=>un1Entry (z i))).det)^α) ∂fullHaar n)=
      ENNReal.ofReal (Real.Gamma (1+(n:ℝ)*α)/Real.Gamma (1+α)^n) := by
  have he (z : FullTorus n) : morrisCircularWeight α 0 z=
      (Complex.normSq (Matrix.vandermonde (fun i=>un1Entry (z i))).det)^α := by
    simp [morrisCircularWeight]
  simp_rw [← he]
  rw [morris_circular_lintegral α 0 hα (by norm_num)]
  congr 1
  clear he
  induction n with
  | zero=>simp [morrisGammaProduct,Real.Gamma_one]
  | succ n ih =>
    unfold morrisGammaProduct at ih ⊢
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,zero_mul,add_zero,zero_add,Nat.cast_succ,pow_succ] at ih ⊢
    rw [ih]
    have hG := (Real.Gamma_pos_of_pos (show 0<1+α by linarith)).ne'
    have hGn := (Real.Gamma_pos_of_pos (show 0<1+(n:ℝ)*α by positivity)).ne'
    field_simp [hG,hGn]
    <;> ring

/-- The singularity of a negative circular charge lies in a Haar-null
set: the actual Cayley chart maps onto its complement almost everywhere. -/
theorem ae_morris_charge_regular (n : ℕ) :
    ∀ᵐ z : FullTorus n ∂fullHaar n,∀ i,1+un1Entry (z i)≠0 := by
  have hc := cayleyTorus_measurePreserving (N:=n)
  have hm : MeasurableSet {z : FullTorus n | ∀ i,1+un1Entry (z i)≠0} := by
    rw [show {z : FullTorus n | ∀ i,1+un1Entry (z i)≠0}=
      ⋂ i:Fin n,{z : FullTorus n | 1+un1Entry (z i)≠0} by ext z;simp]
    exact MeasurableSet.iInter fun i=>
      (isClosed_eq (continuous_const.add (continuous_un1Entry.comp (continuous_apply i))) continuous_const).measurableSet.compl
  rw [← hc.map_eq,ae_map_iff hc.measurable.aemeasurable hm]
  exact Filter.Eventually.of_forall fun x i=>scalarCayleyChart_one_add_ne_zero (x i)


end TruthMines.Core.Probability.GaussianSpectral
