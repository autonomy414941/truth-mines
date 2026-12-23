module
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-! # Analyticity of an absolutely exponentially dominated complex Laplace integral

The power series is taken in the original normed parameter space; no
separate-holomorphy-to-joint-holomorphy principle is assumed. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology
namespace TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
set_option autoImplicit false
variable {E X:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [MeasurableSpace X]

private def laplacePower (m:ℕ)(L:E →L[ℂ] ℂ):ContinuousMultilinearMap ℂ (fun _:Fin m=>E) ℂ:=
  (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin m) ℂ).compContinuousLinearMap (fun _=>L)

private theorem continuous_laplacePower (m:ℕ):Continuous (laplacePower (E:=E) m):=by
  exact (ContinuousMultilinearMap.compContinuousLinearMapLRight
      (E:=fun _:Fin m=>E) (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin m) ℂ)).cont.comp (continuous_pi (fun _=>continuous_id))

private theorem norm_laplacePower (m:ℕ)(L:E →L[ℂ] ℂ):‖laplacePower m L‖≤‖L‖^m:=by
  simpa only [laplacePower,ContinuousMultilinearMap.norm_mkPiAlgebra,one_mul,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin] using (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin m) ℂ).norm_compContinuousLinearMap_le (fun _=>L)

private theorem laplacePower_apply (m:ℕ)(L:E →L[ℂ] ℂ)(y:E):
    laplacePower m L (fun _=>y)=(L y)^m:=by
  change (∏_:Fin m,L y)=(L y)^m;simp

private def laplaceTerm (m:ℕ)(c:ℂ)(L:E →L[ℂ] ℂ):ContinuousMultilinearMap ℂ (fun _:Fin m=>E) ℂ:=
  (c/(m.factorial:ℂ)) • laplacePower m L

private theorem laplaceTerm_bound (m:ℕ)(c:ℂ)(L:E →L[ℂ] ℂ):
    ‖laplaceTerm m c L‖ ≤ ‖c‖*(‖L‖^m/(m.factorial:ℝ)):=by
  unfold laplaceTerm
  rw [norm_smul,norm_div,Complex.norm_natCast]
  calc
    _≤(‖c‖/(m.factorial:ℝ))*‖L‖^m:=by gcongr;exact norm_laplacePower m L
    _=_:=by ring

private theorem laplaceTerm_diag (m:ℕ)(c:ℂ)(L:E→L[ℂ]ℂ)(y:E):
    laplaceTerm m c L (fun _=>y)=c*((L y)^m/(m.factorial:ℂ)):=by
  change (c/(m.factorial:ℂ))*laplacePower m L (fun _=>y)=_
  rw [laplacePower_apply];ring

/-- Absolute exponential moments on the *operator norm* give joint
analyticity in the complete parameter, with a multilinear power series. -/
theorem analyticOnNhd_laplace {μ:Measure X}(w:X→ℂ)(L:X→(E →L[ℂ] ℂ))
    (hw:StronglyMeasurable w)(hL:StronglyMeasurable L)
    (mom:∀R:ℝ,0≤R→Integrable (fun x=>‖w x‖*Real.exp (R*‖L x‖)) μ):
    AnalyticOnNhd ℂ (fun z:E=>∫x,w x*Complex.exp (L x z) ∂μ) univ:=by
  intro a _
  let c:=fun x=>w x*Complex.exp (L x a)
  have he (z:E):StronglyMeasurable (fun x=>L x z):=
    (ContinuousLinearMap.apply ℂ ℂ z).continuous.comp_stronglyMeasurable hL
  have hc:StronglyMeasurable c:=hw.mul (Complex.continuous_exp.comp_stronglyMeasurable (he a))
  let B:=fun x=>‖c x‖*Real.exp ‖L x‖
  have hB:Integrable B μ:=by
    apply (mom (‖a‖+1) (by positivity)).mono'
      (hc.norm.mul (Real.continuous_exp.comp_stronglyMeasurable hL.norm)).aestronglyMeasurable
    filter_upwards with x
    change ‖‖w x*Complex.exp (L x a)‖*Real.exp ‖L x‖‖≤_
    rw [Real.norm_of_nonneg (by positivity),norm_mul,Complex.norm_exp,mul_assoc,←Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    have h₁:=Complex.re_le_norm (L x a)
    have h₂:=(L x).le_opNorm a
    nlinarith
  let C:=fun (m:ℕ)(x:X)=>laplaceTerm m (c x) (L x)
  let p:FormalMultilinearSeries ℂ E ℂ:=fun m=>∫x,C m x ∂μ
  have mC (m:ℕ):StronglyMeasurable (C m):=
    ((hc.measurable.div_const _).stronglyMeasurable).smul ((continuous_laplacePower m).comp_stronglyMeasurable hL)
  let b:=fun (m:ℕ)(x:X)=>‖c x‖*(‖L x‖^m/(m.factorial:ℝ))
  have Cb (m:ℕ)(x:X):‖C m x‖≤b m x:=laplaceTerm_bound _ _ _
  have bB (m:ℕ)(x:X):b m x≤B x:=mul_le_mul_of_nonneg_left
    (Real.pow_div_factorial_le_exp ‖L x‖ (norm_nonneg _) _) (norm_nonneg _)
  have iC (m:ℕ):Integrable (C m) μ:=hB.mono' (mC m).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun x=>(Cb m x).trans (bB m x)))
  have radius:(1:ℝ≥0∞)≤p.radius:=by
    apply p.le_radius_of_bound (∫x,B x ∂μ) (r:=(1:ℝ≥0))
    intro m
    simp only [NNReal.coe_one,one_pow,mul_one]
    exact (norm_integral_le_integral_norm _).trans (integral_mono (iC m).norm hB (fun x=>(Cb m x).trans (bB m x)))
  refine ⟨p,1,⟨radius,by norm_num,?_⟩⟩
  intro y hy
  have hy':‖y‖≤1:=by
    have hh:‖y‖ₑ < 1:=by simpa using hy
    exact (ENNReal.ofReal_le_one.mp (by simpa only [ofReal_norm] using hh.le))
  have evalp (m:ℕ):p m (fun _=>y)=∫x, c x*((L x y)^m/(m.factorial:ℂ)) ∂μ:=by
    change (∫x,C m x ∂μ) (fun _=>y)=_
    rw [ContinuousMultilinearMap.integral_apply (iC m)]
    exact integral_congr_ae (Filter.Eventually.of_forall (fun x=>laplaceTerm_diag m (c x) (L x) y))
  simp_rw [evalp]
  have sumB (x:X):HasSum (fun m=>b m x) (B x):=by
    simpa only [b,B,Real.exp_eq_exp_ℝ] using (NormedSpace.expSeries_div_hasSum_exp ‖L x‖).mul_left ‖c x‖
  apply hasSum_integral_of_dominated_convergence b
  · intro m;exact (hc.mul ((((he y).measurable.pow_const _).div_const _).stronglyMeasurable)).aestronglyMeasurable
  · intro m;filter_upwards with x
    rw [norm_mul,norm_div,norm_pow,Complex.norm_natCast]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply div_le_div_of_nonneg_right _ (by positivity)
    gcongr
    exact ((L x).le_opNorm _).trans ((mul_le_mul_of_nonneg_left hy' (norm_nonneg _)).trans_eq (mul_one _))
  · exact Filter.Eventually.of_forall (fun x=>(sumB x).summable)
  · exact hB.congr (Filter.Eventually.of_forall (fun x=>(sumB x).tsum_eq.symm))
  · filter_upwards with x
    have H:HasSum (fun m:ℕ=>c x*((L x y)^m/(m.factorial:ℂ))) (c x*Complex.exp (L x y)):=by
      simpa only [Complex.exp_eq_exp_ℂ] using (NormedSpace.expSeries_div_hasSum_exp (L x y)).mul_left (c x)
    simpa only [c,map_add,Complex.exp_add,mul_assoc] using H

end TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
end
#print axioms TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.analyticOnNhd_laplace
