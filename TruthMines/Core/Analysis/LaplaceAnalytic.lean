module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Joint complex analyticity of Laplace integrals with an integrable
local exponential margin. This is the common power-series proof used by
entire Whittaker-type transforms and bounded Fourier–Laplace tubes. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Complex
open scoped BigOperators Topology NNReal ENNReal
namespace TruthMines.Core.Analysis.LaplaceAnalytic

variable {X H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [NormedSpace ℂ H]

private def laplacePower (n : ℕ) (L : H →L[ℂ] ℂ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin n => H) ℂ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).compContinuousLinearMap (fun _ => L)

private theorem continuous_laplacePower (n : ℕ) :
    Continuous (laplacePower (H := H) n) :=
  (ContinuousMultilinearMap.compContinuousLinearMapLRight
    (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ)).cont.comp
      (continuous_pi (fun _ => continuous_id))

private theorem norm_laplacePower_le (n : ℕ) (L : H →L[ℂ] ℂ) :
    ‖laplacePower n L‖ ≤ ‖L‖^n := by
  simpa only [laplacePower,ContinuousMultilinearMap.norm_mkPiAlgebra,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,one_mul] using
    (ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ)
      (fun _ : Fin n => L))

private theorem laplacePower_diagonal (n : ℕ) (L : H →L[ℂ] ℂ) (h : H) :
    laplacePower n L (fun _ => h) = (L h)^n := by
  simp only [laplacePower,ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

/-- An absolute integrable exponential moment on any positive-radius
neighborhood of the center gives the actual jointly holomorphic Laplace
integral. The coefficients are the integrals of full continuous
multilinear moments in the parameter space. -/
theorem analyticAt_laplace_of_integrable_exp_margin (μ : Measure X)
    (L : X → H →L[ℂ] ℂ) (hL : AEStronglyMeasurable L μ)
    (f : X → ℂ) (hf : AEStronglyMeasurable f μ) (z₀ : H)
    {r : ℝ≥0} (hr : 0<(r:ℝ))
    (hInt : Integrable (fun x => ‖f x*Complex.exp (L x z₀)‖*
      Real.exp ((r:ℝ)*‖L x‖)) μ) :
    AnalyticAt ℂ (fun z : H => ∫ x, f x*Complex.exp (L x z) ∂μ) z₀ := by
  let a (x : X) := f x*Complex.exp (L x z₀)
  let g (x : X) := ‖a x‖ * Real.exp ((r:ℝ)*‖L x‖)
  have hg : Integrable g μ := hInt
  have hEva (z : H) : AEStronglyMeasurable (fun x : X => L x z) μ :=
    (ContinuousLinearMap.apply ℂ ℂ z).continuous.comp_aestronglyMeasurable hL
  have hA : AEStronglyMeasurable a μ :=
    hf.mul (Complex.continuous_exp.comp_aestronglyMeasurable (hEva z₀))
  let J (n : ℕ) (x : X) : ContinuousMultilinearMap ℂ (fun _ : Fin n => H) ℂ :=
    (a x/(n.factorial:ℂ)) • laplacePower n (L x)
  have hJmeas (n : ℕ) : AEStronglyMeasurable (J n) μ := by
    change AEStronglyMeasurable (fun x : X => (a x/(n.factorial:ℂ)) • laplacePower n (L x)) μ
    simp only [div_eq_mul_inv]
    exact (hA.mul aestronglyMeasurable_const).smul
      ((continuous_laplacePower n).comp_aestronglyMeasurable hL)
  have hWeighted (n : ℕ) : ∀ᵐ x ∂μ, ‖J n x‖*(r:ℝ)^n ≤ g x := by
    apply Eventually.of_forall
    intro x
    have hExp := Real.pow_div_factorial_le_exp _ (show 0≤(r:ℝ)*‖L x‖ by positivity) n
    change ‖(a x/(n.factorial:ℂ)) • laplacePower n (L x)‖*(r:ℝ)^n ≤ g x
    rw [norm_smul,norm_div,Complex.norm_natCast,mul_assoc]
    calc
      _ ≤ (‖a x‖/(n.factorial:ℝ))*(‖L x‖^n*(r:ℝ)^n) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (norm_laplacePower_le n (L x)) (pow_nonneg hr.le _))
          (by positivity)
      _ = ‖a x‖*(((r:ℝ)*‖L x‖)^n/(n.factorial:ℝ)) := by rw [mul_pow]; ring
      _ ≤ g x := mul_le_mul_of_nonneg_left hExp (norm_nonneg _)
  have hJint (n : ℕ) : Integrable (J n) μ := by
    refine (hg.div_const ((r:ℝ)^n)).mono' (hJmeas n) ?_
    filter_upwards [hWeighted n] with q hq
    exact (le_div_iff₀ (pow_pos hr _)).2 hq
  let p : FormalMultilinearSeries ℂ H ℂ := fun n => ∫ x, J n x ∂μ
  let A₀ : ℝ := ∫ x, g x ∂μ
  have hRadius : (r : ℝ≥0∞) ≤ p.radius := by
    apply p.le_radius_of_bound A₀
    intro n
    calc
      _ ≤ (∫ x, ‖J n x‖ ∂μ)*(r:ℝ)^n :=
        mul_le_mul_of_nonneg_right (norm_integral_le_integral_norm _) (pow_nonneg hr.le _)
      _ = ∫ x, ‖J n x‖*(r:ℝ)^n ∂μ := (integral_mul_const _ _).symm
      _ ≤ A₀ := integral_mono_ae ((hJint n).norm.mul_const _) hg (hWeighted n)
  refine ⟨p, (r:ℝ≥0∞),⟨hRadius,ENNReal.coe_pos.mpr (NNReal.coe_pos.mp hr),?_⟩⟩
  intro h hh
  have hh' : ‖h‖ < (r:ℝ) := by
    simpa only [Metric.eball_coe,Metric.mem_ball,dist_zero_right] using hh
  let s := ‖h‖/(r:ℝ)
  have hs₀ : 0 ≤ s := div_nonneg (norm_nonneg _) hr.le
  have hs₁ : s < 1 := (div_lt_one hr).2 hh'
  let T (n : ℕ) (x : X) : ℂ := J n x (fun _ => h)
  have hTval (n : ℕ) (x : X) :
      T n x = a x*((L x h)^n/(n.factorial:ℂ)) := by
    simp only [T,J,ContinuousMultilinearMap.smul_apply,laplacePower_diagonal,smul_eq_mul]
    ring
  have hTint (n : ℕ) : Integrable (T n) μ := by
    exact (ContinuousMultilinearMap.apply ℂ (fun _ : Fin n => H) ℂ (fun _ => h)).integrable_comp
      (hJint n)
  have hScale (n : ℕ) : (r:ℝ)^n*s^n = ‖h‖^n := by
    rw [← mul_pow]
    have he : (r:ℝ)*s = ‖h‖ := by dsimp [s]; field_simp [hr.ne']
    rw [he]
  have hTBound (n : ℕ) : ∀ᵐ x ∂μ, ‖T n x‖ ≤ g x*s^n := by
    filter_upwards [hWeighted n] with q hq
    calc
      _ ≤ ‖J n q‖ * ‖h‖^n := by
        simpa only [T,Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
          ((J n q).le_opNorm (fun _ => h))
      _ = (‖J n q‖*(r:ℝ)^n)*s^n := by rw [mul_assoc,hScale]
      _ ≤ _ := mul_le_mul_of_nonneg_right hq (pow_nonneg hs₀ _)
  have hTsum : Summable (fun n => ∫ x, ‖T n x‖ ∂μ) := by
    apply ((summable_geometric_of_lt_one hs₀ hs₁).mul_left A₀).of_norm_bounded
    intro n
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    calc
      _ ≤ ∫ x, g x*s^n ∂μ := integral_mono_ae (hTint n).norm (hg.mul_const _) (hTBound n)
      _ = A₀*s^n := integral_mul_const _ _
  have hTerm (n : ℕ) : (p n fun _ => h) = ∫ x, T n x ∂μ :=
    ContinuousMultilinearMap.integral_apply (hJint n) _
  have hSumz (x : X) :
      HasSum (fun n => T n x) (f x*Complex.exp (L x (z₀+h))) := by
    simp only [hTval]
    rw [map_add,Complex.exp_add,← mul_assoc]
    apply HasSum.mul_left
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have hS := hasSum_integral_of_summable_integral_norm hTint hTsum
  have heq : (∫ x, ∑' n, T n x ∂μ) = ∫ x, f x*Complex.exp (L x (z₀+h)) ∂μ := by
    exact integral_congr_ae (Eventually.of_forall fun x => (hSumz x).tsum_eq)
  rw [heq] at hS
  have heqTerm : (fun n : ℕ => ∫ x, T n x ∂μ) =
      (fun n : ℕ => p n (fun _ : Fin n => h)) := by
    funext n
    exact (hTerm n).symm
  rw [heqTerm] at hS
  exact hS


end TruthMines.Core.Analysis.LaplaceAnalytic
