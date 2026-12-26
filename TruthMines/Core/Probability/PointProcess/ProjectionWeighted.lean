/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.PointProcess.ProjectionFactorial
public import TruthMines.Core.MeasureTheory.GaugeTheory.SmallField.ProductChart

/-! # Transport of projection correlations to a reference measure -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory Complex
open scoped BigOperators ENNReal
namespace TruthMines.Core.Probability.ProjectionKernel

open TruthMines.Core.MeasureTheory.GaugeTheory
variable {k : ℕ}

/-- Transport an orthogonal-projection kernel from a weighted measure
to its reference measure by multiplying by the two square-root densities. -/
def weightedKernel {X : Type*} (w : X→ℝ) (K : X→X→ℂ) (x y : X) : ℂ :=
  (Real.sqrt (w x):ℂ)*K x y*(Real.sqrt (w y):ℂ)

theorem weightedCorrelation_eq {X : Type*} (w : X→ℝ) (hw : ∀ x,0≤w x) (K : X→X→ℂ) (x : Fin k→X) :
    correlationDeterminant (weightedKernel w K) x=((∏ i,w (x i):ℝ):ℂ)*correlationDeterminant K x := by
  let D : Matrix (Fin k) (Fin k) ℂ := Matrix.diagonal fun i=>(Real.sqrt (w (x i)):ℂ)
  let B : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun i j=>K (x i) (x j)
  have he : (Matrix.of fun i j=>weightedKernel w K (x i) (x j))=D*B*D := by
    ext i j
    simp [D,B,weightedKernel,Matrix.diagonal_mul,Matrix.mul_diagonal]
  rw [correlationDeterminant,he,Matrix.det_mul,Matrix.det_mul]
  change D.det*correlationDeterminant K x*D.det=_
  rw [show D.det*correlationDeterminant K x*D.det=D.det^2*correlationDeterminant K x by ring]
  change (Matrix.diagonal (fun i : Fin k=>(Real.sqrt (w (x i)):ℂ))).det^2*correlationDeterminant K x=_
  rw [Matrix.det_diagonal,← Finset.prod_pow]
  simp_rw [← Complex.ofReal_pow,Real.sq_sqrt (hw _),Complex.ofReal_prod]

theorem weightedCorrelation_re {X : Type*} (w : X→ℝ) (hw : ∀ x,0≤w x) (K : X→X→ℂ) (x : Fin k→X) :
    (correlationDeterminant (weightedKernel w K) x).re=
      (∏ i,w (x i))*(correlationDeterminant K x).re := by
  rw [weightedCorrelation_eq w hw K x,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem law_marginal_weighted {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [SigmaFinite μ] [SigmaFinite ν]
    (w : X→ℝ) (hw : ∀ x,0≤w x) (hmw : Measurable w)
    (hμ : μ=ν.withDensity (fun x=>ENNReal.ofReal (w x)))
    (m k : ℕ) (f : Fin (m+k)→X→ℂ) (hf : ∀ i,Measurable (f i))
    (hi : ∀ i j,Integrable (fun x=>f i x*star (f j x)) μ)
    (ho : ∀ i j,(∫ x,f i x*star (f j x) ∂μ)=if i=j then 1 else 0) :
    Measure.map (fun z : Fin (m+k)→X=>z∘Fin.natAdd m) (law μ f)=
      (Measure.pi fun _ : Fin k=>ν).withDensity (fun z=>
        ENNReal.ofReal ((m.factorial:ℝ)*(correlationDeterminant (weightedKernel w (featureKernel f)) z).re/(m+k).factorial)) := by
  have hpi : Measure.pi (fun _ : Fin k=>μ)=(Measure.pi fun _ : Fin k=>ν).withDensity
      (fun x=>∏ i : Fin k,ENNReal.ofReal (w (x i))) := by
    let g : Fin k→X→ℝ≥0∞ := fun _ x=>ENNReal.ofReal (w x)
    have hg (i : Fin k) : Measurable (g i) := ENNReal.measurable_ofReal.comp hmw
    have hs (i : Fin k) : SigmaFinite (ν.withDensity (g i)) := by
      change SigmaFinite (ν.withDensity (fun x=>ENNReal.ofReal (w x)))
      rw [← hμ]; infer_instance
    simpa only [g,← hμ] using (@finite_pi_withDensity (Fin k) X inferInstance inferInstance ν inferInstance g hg hs)
  have hg : Measurable (fun x : Fin k→X=>∏ i : Fin k,ENNReal.ofReal (w (x i))) :=
    Finset.measurable_prod _ (fun i _=>(ENNReal.measurable_ofReal.comp hmw).comp (measurable_pi_apply i))
  have hd : Measurable (fun z : Fin k→X=>ENNReal.ofReal
      ((m.factorial:ℝ)*(correlationDeterminant (featureKernel f) z).re/(m+k).factorial)) :=
    ENNReal.measurable_ofReal.comp ((measurable_const.mul (Complex.measurable_re.comp
      (measurable_featureDet f hf))).div_const _)
  rw [law_marginal f hf hi ho,hpi,← withDensity_mul _ hg hd]
  congr 1
  funext x
  change (∏ i : Fin k,ENNReal.ofReal (w (x i))) *
    ENNReal.ofReal ((m.factorial:ℝ)*(correlationDeterminant (featureKernel f) x).re/(m+k).factorial)=_
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _=>hw _),
    ← ENNReal.ofReal_mul (prod_nonneg fun i _=>hw _)]
  congr 1
  rw [weightedCorrelation_re w hw (featureKernel f) x]
  ring

theorem law_factorial_correlation_weighted {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [SigmaFinite μ] [SigmaFinite ν]
    (w : X→ℝ) (hw : ∀ x,0≤w x) (hmw : Measurable w)
    (hμ : μ=ν.withDensity (fun x=>ENNReal.ofReal (w x)))
    (m k : ℕ) (f : Fin (m+k)→X→ℂ) (hf : ∀ i,Measurable (f i))
    (hi : ∀ i j,Integrable (fun x=>f i x*star (f j x)) μ)
    (ho : ∀ i j,(∫ x,f i x*star (f j x) ∂μ)=if i=j then 1 else 0) :
    ((m+k).descFactorial k:ℝ≥0∞) • Measure.map
      (fun z : Fin (m+k)→X=>z∘Fin.natAdd m) (law μ f)=
      (Measure.pi fun _ : Fin k=>ν).withDensity (fun z=>
        ENNReal.ofReal (correlationDeterminant (weightedKernel w (featureKernel f)) z).re) := by
  rw [law_marginal_weighted μ ν w hw hmw hμ m k f hf hi ho,← withDensity_smul' _ _ (by simp)]
  congr 1
  funext x
  rw [Pi.smul_apply,smul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have h := Nat.factorial_mul_descFactorial (n:=m+k) (k:=k) (by omega : k≤m+k)
  rw [Nat.add_sub_cancel_right,mul_comm] at h
  have hR : ((m+k).descFactorial k:ℝ)*(m.factorial:ℝ)=((m+k).factorial:ℝ) := by exact_mod_cast h
  rw [← mul_div_assoc,← mul_assoc,hR,mul_div_cancel_left₀ _ (by exact_mod_cast Nat.factorial_ne_zero (m+k))]

theorem law_factorialMeasure_weighted {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [SigmaFinite μ] [SigmaFinite ν]
    (w : X→ℝ) (hw : ∀ x,0≤w x) (hmw : Measurable w)
    (hμ : μ=ν.withDensity (fun x=>ENNReal.ofReal (w x)))
    (m k : ℕ) (f : Fin (m+k)→X→ℂ) (hf : ∀ i,Measurable (f i))
    (hi : ∀ i j,Integrable (fun x=>f i x*star (f j x)) μ)
    (ho : ∀ i j,(∫ x,f i x*star (f j x) ∂μ)=if i=j then 1 else 0) :
    factorialMeasure (law μ f) k=(Measure.pi fun _ : Fin k=>ν).withDensity (fun z=>
        ENNReal.ofReal (correlationDeterminant (weightedKernel w (featureKernel f)) z).re) := by
  rw [law_factorialMeasure f hf]
  exact law_factorial_correlation_weighted μ ν w hw hmw hμ m k f hf hi ho

end TruthMines.Core.Probability.ProjectionKernel
