/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.HuaPickrell
public import TruthMines.Core.Probability.FreeProbability.BetaHermite
public import TruthMines.Core.Probability.GammaDirichlet

/-! # Arrow-coordinate integrals for the Cauchy beta ensemble

The characteristic polynomial evaluated at i relates the old and new
Cauchy radial weights under the actual interlacing arrow chart. A
weighted positive-orthant Mellin integral supplies the radial factor
at every positive interaction parameter.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Real Finset Matrix Complex Polynomial
open scoped ENNReal NNReal
open TruthMines.Core.Probability.DirichletSimplex
open TruthMines.Core.MeasureTheory.GaugeTheory
namespace TruthMines.Core.Probability.GaussianSpectral

def radialProduct {n : ℕ} (x : Fin n→ℝ) : ℝ := ∏ i,(1+(x i)^2)
private def complexRoot {n : ℕ} (x : Fin n→ℝ) : ℂ := ∏ i,(Complex.I-(x i:ℂ))

private theorem rootFactor_ne (x : ℝ) : Complex.I-(x:ℂ)≠0 := by
  intro h
  have hi:=congrArg Complex.im h
  simp at hi

private theorem eval_dixonRoot_I {n : ℕ} (x : Fin n→ℝ) :
    (dixonRootPoly x).eval₂ Complex.ofRealHom Complex.I=complexRoot x := by
  simp [dixonRootPoly,complexRoot,Polynomial.eval₂_finsetProd]

private theorem eval_dixonNode_I {n : ℕ} (x : Fin (n+1)→ℝ) (i : Fin (n+1)) :
    (dixonNodePoly x i).eval₂ Complex.ofRealHom Complex.I=
      complexRoot x/(Complex.I-(x i:ℂ)) := by
  apply (eq_div_iff (rootFactor_ne _)).2
  rw [dixonNodePoly,eval_dixonRoot_I]
  unfold complexRoot
  rw [Fin.prod_univ_succAbove (fun j : Fin (n+1)=>Complex.I-(x j:ℂ)) i]
  ring

private theorem root_normSq {n : ℕ} (x : Fin n→ℝ) :
    Complex.normSq (complexRoot x)=radialProduct x := by
  unfold complexRoot radialProduct
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i _
  simp [Complex.normSq_apply]
  ring

private theorem arrow_eval_I {n : ℕ} (x v : Fin (n+1)→ℝ) (c : ℝ) :
    (arrowPolynomial x v c).eval₂ Complex.ofRealHom Complex.I=
      complexRoot x*(Complex.I-(c:ℂ)-∑ i,(v i:ℂ)/(Complex.I-(x i:ℂ))) := by
  simp only [arrowPolynomial,Polynomial.eval₂_sub,Polynomial.eval₂_mul,Polynomial.eval₂_X,
    Polynomial.eval₂_C,Complex.ofRealHom_eq_coe,eval_dixonRoot_I,dixonMixturePoly,
    Polynomial.eval₂_finsetSum,eval_dixonNode_I]
  rw [mul_sub,Finset.mul_sum]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro i _
    ring

private theorem arrow_fraction_re (x v : ℝ) :
    ((v:ℂ)/(Complex.I-(x:ℂ))).re= -(v*x)/(1+x^2) := by
  rw [Complex.div_re]
  simp [Complex.normSq_apply]
  ring

private theorem arrow_fraction_im (x v : ℝ) :
    ((v:ℂ)/(Complex.I-(x:ℂ))).im= -v/(1+x^2) := by
  rw [Complex.div_im]
  simp [Complex.normSq_apply]
  ring

def arrowRadialShift {n : ℕ} (x v : Fin (n+1)→ℝ) : ℝ := ∑ i,v i*x i/(1+(x i)^2)
def arrowRadialSum {n : ℕ} (x v : Fin (n+1)→ℝ) : ℝ := ∑ i,v i/(1+(x i)^2)

private theorem arrow_head_normSq {n : ℕ} (x v : Fin (n+1)→ℝ) (c : ℝ) :
    Complex.normSq (Complex.I-(c:ℂ)-∑ i,(v i:ℂ)/(Complex.I-(x i:ℂ)))=
      (c-arrowRadialShift x v)^2+(1+arrowRadialSum x v)^2 := by
  have hR : (∑ i,(v i:ℂ)/(Complex.I-(x i:ℂ))).re=∑ i, -(v i*x i)/(1+(x i)^2) := by
    change Complex.reAddGroupHom (∑ i,(v i:ℂ)/(Complex.I-(x i:ℂ)))=_
    rw [_root_.map_sum]
    exact Finset.sum_congr rfl fun i _=>arrow_fraction_re (x i) (v i)
  have hI : (∑ i,(v i:ℂ)/(Complex.I-(x i:ℂ))).im=∑ i, -v i/(1+(x i)^2) := by
    change Complex.imAddGroupHom (∑ i,(v i:ℂ)/(Complex.I-(x i:ℂ)))=_
    rw [_root_.map_sum]
    exact Finset.sum_congr rfl fun i _=>arrow_fraction_im (x i) (v i)
  rw [Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
    hR,hI,zero_sub,sub_zero,neg_div,Finset.sum_neg_distrib,sub_neg_eq_add,arrowRadialShift,arrowRadialSum,pow_two]
  ring

theorem arrow_radialProduct {n : ℕ} {x : Fin (n+1)→ℝ} (hx : StrictMono x)
    (y : Fin (n+2)→ℝ) :
    radialProduct y=radialProduct x*
      ((arrowTrace x y-arrowRadialShift x (arrowCoupling x y))^2+
        (1+arrowRadialSum x (arrowCoupling x y))^2) := by
  have h:=congrArg (fun f : ℝ[X]=>Complex.normSq (f.eval₂ Complex.ofRealHom Complex.I))
    (arrowPolynomial_coordinates hx y)
  change Complex.normSq ((arrowPolynomial x (arrowCoupling x y) (arrowTrace x y)).eval₂ Complex.ofRealHom Complex.I)=
    Complex.normSq ((dixonRootPoly y).eval₂ Complex.ofRealHom Complex.I) at h
  rw [arrow_eval_I,eval_dixonRoot_I,map_mul,root_normSq,root_normSq,arrow_head_normSq] at h
  exact h.symm


def positivePowerPDF (a : ℝ) (x : ℝ) : ℝ≥0∞ :=
  (Ioi (0:ℝ)).indicator (fun u=>ENNReal.ofReal (u^(a-1))) x

def positivePowerMeasure (a : ℝ) : Measure ℝ := volume.withDensity (positivePowerPDF a)

theorem measurable_positivePowerPDF (a : ℝ) : Measurable (positivePowerPDF a) := by
  unfold positivePowerPDF
  apply Measurable.indicator _ measurableSet_Ioi
  fun_prop

instance positivePowerSigmaFinite (a : ℝ) : SigmaFinite (positivePowerMeasure a) := by
  unfold positivePowerMeasure
  apply SigmaFinite.withDensity_of_ne_top'
  intro x
  by_cases hx : x∈Ioi (0:ℝ) <;> simp [positivePowerPDF,hx]

theorem positivePower_laplace {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    (∫⁻ v,ENNReal.ofReal (Real.exp (-b*max v 0)) ∂positivePowerMeasure a)=
      ENNReal.ofReal (b^(-a)*Real.Gamma a) := by
  rw [positivePowerMeasure,lintegral_withDensity_eq_lintegral_mul _ (measurable_positivePowerPDF a) (by fun_prop),
    ← gamma_lintegral_scale a b ha hb,← lintegral_indicator measurableSet_Ioi]
  apply lintegral_congr
  intro v
  by_cases hv : 0<v
  · change positivePowerPDF a v*ENNReal.ofReal (Real.exp (-b*max v 0))=
      (Ioi (0:ℝ)).indicator (fun x=>ENNReal.ofReal (x^(a-1)*Real.exp (-b*x))) v
    rw [positivePowerPDF,Set.indicator_of_mem (show v∈Ioi (0:ℝ) from hv),Set.indicator_of_mem (show v∈Ioi (0:ℝ) from hv),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hv.le _),max_eq_left hv.le]
  · simp [positivePowerPDF,hv]

private theorem product_lintegral_via_density {I X : Type*} [Fintype I] [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (f : I→X→ℝ≥0∞) (hf : ∀ i,Measurable (f i))
    (hfin : ∀ i x,f i x≠⊤) :
    (∫⁻ x : I→X,∏ i,f i (x i) ∂Measure.pi (fun _ : I=>μ))=∏ i,∫⁻ x,f i x ∂μ := by
  haveI (i : I) : SigmaFinite (μ.withDensity (f i)) := SigmaFinite.withDensity_of_ne_top' (hfin i)
  have h:=congrArg (fun η : Measure (I→X)=>η Set.univ) (finite_pi_withDensity μ f hf)
  simp_rw [Measure.pi_univ,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at h
  exact h.symm

def positiveOrthant (n : ℕ) : Set (Fin n→ℝ) := {v | ∀ i,0<v i}
def powerPi (n : ℕ) (a : ℝ) : Measure (Fin n→ℝ) := Measure.pi fun _=>positivePowerMeasure a

def scaledSum {n : ℕ} (b : Fin n→ℝ) (v : Fin n→ℝ) : ℝ := ∑ i,max (v i) 0/b i

theorem powerPi_laplace {n : ℕ} (a t : ℝ) (b : Fin n→ℝ)
    (ha : 0<a) (ht : 0<t) (hb : ∀ i,0<b i) :
    (∫⁻ v,ENNReal.ofReal (Real.exp (-t*scaledSum b v)) ∂powerPi n a)=
      ENNReal.ofReal ((∏ i,(b i)^a*Real.Gamma a)*t^(-((n:ℝ)*a))) := by
  let f : Fin n→ℝ→ℝ≥0∞:=fun i v=>ENNReal.ofReal (Real.exp (-(t/b i)*max v 0))
  have hf (i : Fin n) : Measurable (f i) := by unfold f;fun_prop
  have he (v : Fin n→ℝ) : ENNReal.ofReal (Real.exp (-t*scaledSum b v))=∏ i,f i (v i) := by
    unfold f
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _=>(Real.exp_pos _).le),← Real.exp_sum]
    congr 2
    unfold scaledSum
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _=>by ring
  simp_rw [he]
  rw [powerPi,product_lintegral_via_density _ f hf (fun i v=>ENNReal.ofReal_ne_top)]
  have hi (i : Fin n) : (∫⁻ v,f i v ∂positivePowerMeasure a)=
      ENNReal.ofReal ((b i)^a*Real.Gamma a*t^(-a)) := by
    unfold f
    rw [positivePower_laplace ha (div_pos ht (hb i))]
    congr 1
    rw [Real.div_rpow ht.le (hb i).le,Real.rpow_neg (hb i).le,div_inv_eq_mul]
    ring
  simp_rw [hi]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _=>mul_nonneg
    (mul_nonneg (Real.rpow_nonneg (hb i).le _) (Real.Gamma_pos_of_pos ha).le)
    (Real.rpow_nonneg ht.le _)),Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  congr 1
  rw [← Real.rpow_natCast,← Real.rpow_mul ht.le]
  congr 2
  ring

/-- Weighted positive-orthant beta-prime integral, by the adopted
Mellin/Laplace theorem. -/
theorem powerPi_radial {n : ℕ} (a q : ℝ) (b : Fin n→ℝ)
    (ha : 0<a) (hq : (n:ℝ)*a<q) (hb : ∀ i,0<b i) :
    (∫⁻ v,ENNReal.ofReal ((1+scaledSum b v)^(-q)) ∂powerPi n a)=
      ENNReal.ofReal ((∏ i,(b i)^a*Real.Gamma a)*Real.Gamma (q-(n:ℝ)*a)/Real.Gamma q) := by
  have hS : Measurable (scaledSum b) := by unfold scaledSum;fun_prop
  have hSn (v : Fin n→ℝ) : 0≤scaledSum b v :=
    Finset.sum_nonneg fun i _=>div_nonneg (le_max_right _ _) (hb i).le
  have hc : 0<(∏ i,(b i)^a*Real.Gamma a) :=
    Finset.prod_pos fun i _=>mul_pos (Real.rpow_pos_of_pos (hb i) _) (Real.Gamma_pos_of_pos ha)
  haveI : SigmaFinite (powerPi n a) := by unfold powerPi;infer_instance
  exact radial_rpow_lintegral_of_laplace _ _ hS hSn ((n:ℝ)*a) _ q (by positivity) hc hq
    (fun t ht=>powerPi_laplace a t b ha ht hb)


end TruthMines.Core.Probability.GaussianSpectral
