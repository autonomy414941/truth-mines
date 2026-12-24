module

public import TruthMines.Core.Analysis.ContourShift
public import TruthMines.Core.Analysis.GaussianIntegral
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Distribution.TemperateGrowth
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Analytic.ChangeOrigin
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Gaussian-regulated Fourier contour shifts, exact charged slices, and exponential Fourier margins. -/

@[expose] public section
set_option autoImplicit false

noncomputable section
open Complex Filter Set MeasureTheory
open scoped Topology Interval RealInnerProductSpace

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube

/-- Gaussian-regulated Fourier slices have the same integral at every
height in the prescribed positive strip. -/
theorem gaussian_horizontal_contour_shift (f : ℂ → ℂ) {y ε B : ℝ}
    (hy : 0 ≤ y) (hε : 0 < ε) (hB : 0 ≤ B)
    (hf : DifferentiableOn ℂ f {z | z.im ∈ Icc 0 y})
    (h : ∀ t v : ℝ, v ∈ Icc 0 y → ‖f (t+v*I)‖ ≤ B*Real.exp (-ε*t^2)) :
    (∫ t : ℝ, f (t:ℂ)) = ∫ t : ℝ, f (t+y*I) := by
  let M (t : ℝ) := B*Real.exp (-ε*t^2)
  have hIntM : Integrable M := (integrable_exp_neg_mul_sq hε).const_mul _
  have hI (v : ℝ) (hv : v ∈ Icc 0 y) : Integrable (fun t : ℝ => f (t+v*I)) := by
    have hc : Continuous (fun t : ℝ => f (t+v*I)) := by
      apply hf.continuousOn.comp_continuous (by fun_prop)
      intro t
      change (↑t+(v:ℂ)*I).im ∈ Icc 0 y
      simpa [Complex.add_im,Complex.mul_im] using hv
    exact hIntM.mono' hc.aestronglyMeasurable (Eventually.of_forall (fun t => h t v hv))
  have h0 : Integrable (fun t : ℝ => f (t:ℂ)) := by
    simpa using hI 0 ⟨le_rfl,hy⟩
  have hpos : Tendsto M atTop (𝓝 0) := by
    have ht : Tendsto (fun t : ℝ => -ε*t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hε)
    have hh : Tendsto (fun t : ℝ => B*Real.exp (-ε*t)) atTop (𝓝 0) := by
      simpa only [Function.comp_def,mul_zero] using (Real.tendsto_exp_atBot.comp ht).const_mul B
    refine squeeze_zero' (Eventually.of_forall (fun _ => by dsimp [M]; positivity)) ?_ hh
    filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht₁
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB
    have haux : t ≤ t^2 := by nlinarith [mul_nonneg (show 0 ≤ t by linarith) (show 0 ≤ t-1 by linarith)]
    exact mul_le_mul_of_nonpos_left haux (neg_nonpos.mpr hε.le)
  have hneg : Tendsto M atBot (𝓝 0) := by
    refine (hpos.comp tendsto_neg_atBot_atTop).congr (fun t => ?_)
    simp [M,Function.comp_apply]
  exact TruthMines.Core.Analysis.ContourShift.horizontal_contour_shift f hy hf h0 (hI y ⟨hy,le_rfl⟩) M h hpos hneg

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube


namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.Fubini

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- Exact orthogonal-product geometry of normalized Euclidean volume:
the slice perpendicular to the displacement can be integrated last. -/
theorem integral_orthogonal_unit_slices (u : E) (hu : ‖u‖ = 1)
    (f : E → ℂ) (hf : Integrable f) :
    (∫ x : E, f x) =
      ∫ p : (ℝ ∙ u)ᗮ, ∫ t : ℝ, f ((p:E)+t•u) := by
  let K : Submodule ℝ E := ℝ ∙ u
  let S : ℝ ≃ₗᵢ[ℝ] K := LinearIsometryEquiv.toSpanUnitSingleton u hu
  let P : WithLp 2 (ℝ × Kᗮ) ≃ₗᵢ[ℝ] WithLp 2 (K × Kᗮ) :=
    LinearIsometryEquiv.withLpProdCongr 2 S (LinearIsometryEquiv.refl ℝ Kᗮ)
  let L := P.trans K.orthogonalDecomposition.symm
  let e : (ℝ × Kᗮ) ≃ᵐ E :=
    (MeasurableEquiv.toLp 2 (ℝ × Kᗮ)).trans L.toMeasurableEquiv
  have he : MeasurePreserving e :=
    (WithLp.volume_preserving_toLp ℝ Kᗮ).trans L.measurePreserving
  have hInt : Integrable (fun q : ℝ × Kᗮ => f (e q)) (volume.prod volume) :=
    (he.integrable_comp_emb e.measurableEmbedding).mpr hf
  have hr (t : ℝ) (p : Kᗮ) : e (t,p) = (p:E)+t•u := by
    change ((K.orthogonalDecomposition.symm)
      (P (WithLp.toLp 2 (t,p)) )) = _
    rw [Submodule.orthogonalDecomposition_symm_apply]
    change ((S t : K):E) + (p:E) = _
    rw [show ((S t : K):E) = t•u from rfl,add_comm]
  calc
    _ = ∫ q : ℝ × Kᗮ, f (e q) := (he.integral_comp' _).symm
    _ = ∫ p : Kᗮ, ∫ t : ℝ, f (e (t,p)) := integral_prod_symm _ hInt
    _ = _ := by simp only [hr]; rfl

/-- A Gaussian-regularized shift of a genuine multidimensional Euclidean
slice, proved by the analytic line integral and actual orthogonal Fubini.
The certificate allows each transverse fiber its own finite scalar bound. -/
theorem multidimensional_gaussian_shift (F : E → E → ℂ) (u : E) (hu : ‖u‖ = 1)
    {y ε : ℝ} (hy : 0 ≤ y) (hε : 0 < ε)
    (hF₀ : Integrable (fun x : E => F x 0))
    (hF₁ : Integrable (fun x : E => F x (y•u)))
    (hHol : ∀ p : (ℝ ∙ u)ᗮ, DifferentiableOn ℂ
      (fun z : ℂ => F ((p:E)+z.re•u) (z.im•u)) {z | z.im ∈ Icc 0 y})
    (hB : ∀ p : (ℝ ∙ u)ᗮ, ∃ B ≥ 0, ∀ t v : ℝ, v ∈ Icc 0 y →
      ‖F ((p:E)+t•u) (v•u)‖ ≤ B*Real.exp (-ε*t^2)) :
    (∫ x : E, F x 0) = ∫ x : E, F x (y•u) := by
  rw [integral_orthogonal_unit_slices u hu _ hF₀,
    integral_orthogonal_unit_slices u hu _ hF₁]
  apply integral_congr_ae
  filter_upwards [] with p
  obtain ⟨B,hB₀,hBp⟩ := hB p
  let f (z : ℂ) := F ((p:E)+z.re•u) (z.im•u)
  have hh (t v : ℝ) (hv : v ∈ Icc 0 y) : ‖f (t+v*I)‖ ≤ B*Real.exp (-ε*t^2) := by
    simpa only [f,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,mul_zero,mul_one,sub_zero,add_zero,zero_add]
      using hBp t v hv
  have h := TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.gaussian_horizontal_contour_shift f hy hε hB₀ (hHol p) hh
  simpa only [f,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,mul_zero,mul_one,sub_zero,add_zero,zero_add,zero_smul]
    using h

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.Fubini


noncomputable section
open Complex Filter Set MeasureTheory
open scoped RealInnerProductSpace
namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def gaussianQuadratic (a x y : E) : ℂ :=
  (‖x-a‖^2 - ‖y‖^2:ℝ) + 2*I*(inner ℝ (x-a) y:ℝ)

def gaussianRegularization (F : E → E → ℂ) (ε : ℝ) (a : E) (x y : E) : ℂ :=
  F x y*Complex.exp (-(ε:ℂ)*gaussianQuadratic a x y)

def gaussianFourierCarrier (F : E → E → ℂ) (ε : ℝ) (a q x y : E) : ℂ :=
  gaussianRegularization F ε a x y *
    Complex.exp ((inner ℝ q y:ℝ)-I*(inner ℝ q x:ℝ))

private theorem complexification_quadratic (a p u : E) (hu : ‖u‖ = 1) (z : ℂ) :
    gaussianQuadratic a (p+z.re • u) (z.im • u) =
    (‖p-a‖^2:ℝ) + 2*(inner ℝ (p-a) u:ℝ)*z + z^2 := by
  have hv : p+z.re • u-a = (p-a)+z.re • u := by abel
  have hN (s : ℝ) : ‖s • u‖^2 = s^2 := by
    rw [norm_smul,hu,mul_one,Real.norm_eq_abs,sq_abs]
  unfold gaussianQuadratic
  rw [hv,norm_add_sq_real,real_inner_smul_right,hN,hN,
    real_inner_smul_right,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hu]
  apply Complex.ext <;> simp [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.sub_re,Complex.sub_im,pow_two] <;> ring

private theorem complexification_phase (p q u : E) (z : ℂ) :
    ((inner ℝ q (z.im • u):ℝ):ℂ)-I*(inner ℝ q (p+z.re • u):ℝ) =
      -I*((inner ℝ q p:ℝ) + (inner ℝ q u:ℝ)*z) := by
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
  apply Complex.ext <;> simp [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.sub_re,Complex.sub_im,pow_two] <;> ring

/-- The genuinely multidimensional Gaussian and Fourier phase restrict
to entire polynomials on every physical line of the log tube. -/
theorem gaussianFourierCarrier_hol_line (F : E → E → ℂ) (ε : ℝ) (a p q u : E)
    (hu : ‖u‖ = 1) {S : Set ℂ}
    (hF : DifferentiableOn ℂ (fun z : ℂ => F (p+z.re • u) (z.im • u)) S) :
    DifferentiableOn ℂ (fun z : ℂ => gaussianFourierCarrier F ε a q (p+z.re • u) (z.im • u)) S := by
  have hE : (fun z : ℂ => gaussianFourierCarrier F ε a q (p+z.re • u) (z.im • u)) =
      fun z : ℂ => F (p+z.re • u) (z.im • u)*
        Complex.exp (-(ε:ℂ)*((‖p-a‖^2:ℝ)+2*(inner ℝ (p-a) u:ℝ)*z+z^2))*
        Complex.exp (-I*((inner ℝ q p:ℝ)+(inner ℝ q u:ℝ)*z)) := by
    funext z
    simp only [gaussianFourierCarrier,gaussianRegularization,complexification_quadratic a p u hu,
      complexification_phase]
  rw [hE]
  exact (hF.mul (by fun_prop)).mul (by fun_prop)

theorem gaussianFourierCarrier_norm (F : E → E → ℂ) (ε : ℝ) (a q x y : E) :
    ‖gaussianFourierCarrier F ε a q x y‖ =
      ‖F x y‖ * Real.exp (-(ε*‖x-a‖^2)+ε*‖y‖^2+inner ℝ q y) := by
  rw [gaussianFourierCarrier,gaussianRegularization,norm_mul,norm_mul,
    Complex.norm_exp,Complex.norm_exp, mul_assoc,← Real.exp_add]
  congr 2
  simp [gaussianQuadratic,Complex.add_re,Complex.mul_re,Complex.sub_re, ← Complex.ofReal_pow]
  ring

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube

noncomputable section
open Filter MeasureTheory

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E]

/-- The Fourier majorant survives every polynomial derivative needed
for the holomorphic inverse integral on an interior convex tube. -/
theorem integrable_norm_pow_exp_neg_mul_norm (μ : Measure E) [μ.HasTemperateGrowth]
    {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    Integrable (fun x : E => ‖x‖^k*Real.exp (-(δ*‖x‖))) μ := by
  let f (x : E) := Real.exp (-(δ*‖x‖))
  let l := k+μ.integrablePower
  have h₁ (x : E) : ‖f x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have h₂ (x : E) : ‖x‖^l * ‖f x‖ ≤ (l.factorial:ℝ)/δ^l := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    have hx : 0 ≤ δ*‖x‖ := by positivity
    have hp : (δ*‖x‖)^l ≤ (l.factorial:ℝ)*Real.exp (δ*‖x‖) := by
      have hh := (div_le_iff₀ (show 0 < (l.factorial:ℝ) by positivity)).mp
        (Real.pow_div_factorial_le_exp _ hx l)
      simpa only [mul_comm] using hh
    have he : (δ*‖x‖)^l * Real.exp (-(δ*‖x‖)) ≤ (l.factorial:ℝ) := by
      rw [Real.exp_neg,← div_eq_mul_inv]
      exact (div_le_iff₀ (Real.exp_pos _)).2 hp
    rw [mul_pow] at he
    refine (le_div_iff₀ (pow_pos hδ _)).2 ?_
    convert he using 1
    ring
  have hm : AEStronglyMeasurable f μ := (show Continuous f by dsimp [f]; fun_prop).aestronglyMeasurable
  have hI := integrable_of_le_of_pow_mul_le (μ := μ) h₁ h₂ hm
  convert hI using 1
  ext x
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]


end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube


noncomputable section
open Set
open scoped RealInnerProductSpace

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A uniform angular margin in the convexified domain supplies a seed
slice whose Fourier phase decays in each prescribed frequency direction. -/
theorem select_decay_slice {B : Set E} {y : E} {δ : ℝ} (hδ : 0 < δ)
    (hB : Metric.ball y (2*δ) ⊆ convexHull ℝ B) (q : E) :
    ∃ v ∈ B, (inner ℝ q v)-(inner ℝ q y) ≤ -δ*‖q‖ := by
  let v₀ := y-(δ/‖q‖) • q
  have hr (h : ‖q‖ ≠ 0) : (δ/‖q‖)*‖q‖^2 = δ*‖q‖ := by field_simp
  have hn : ‖(δ/‖q‖) • q‖ ≤ δ := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    by_cases h : ‖q‖ = 0
    · simp [h,hδ.le]
    · rw [div_mul_cancel₀ _ h]
  have hv₀ : v₀ ∈ convexHull ℝ B := hB <| Metric.mem_ball.2 (by
    rw [dist_eq_norm,show v₀-y = -((δ/‖q‖) • q) by dsimp [v₀]; abel,norm_neg]
    exact hn.trans_lt (by linarith))
  have hv : (inner ℝ q v₀) = (inner ℝ q y) - δ*‖q‖ := by
    dsimp only [v₀]
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
    by_cases h : ‖q‖ = 0
    · simp [h]
    · rw [hr h]
  by_contra! hnone
  let L : E →L[ℝ] ℝ := innerSL ℝ q
  let S : Set E := { v | (inner ℝ q y) - δ*‖q‖ < L v }
  have hconv : Convex ℝ S := convex_halfSpace_gt L.isLinear _
  have hSub : B ⊆ S := by
    intro v hv
    have ht := hnone v hv
    change (inner ℝ q y) - δ*‖q‖ < (inner ℝ q v)
    linarith
  have hh := convexHull_min hSub hconv hv₀
  change (inner ℝ q y) - δ*‖q‖ < (inner ℝ q v₀) at hh
  rw [hv] at hh
  exact (lt_irrefl _ hh)

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube


noncomputable section
open Set Filter MeasureTheory Complex
open scoped RealInnerProductSpace BigOperators Topology
namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube

abbrev RealLog (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev ComplexLog (d : ℕ) := EuclideanSpace ℂ (Fin d)

def logIm {d : ℕ} (z : ComplexLog d) : RealLog d :=
  WithLp.toLp 2 (fun i => (z i).im)

def FourierPhase {d : ℕ} (q : RealLog d) : ComplexLog d →L[ℂ] ℂ :=
  Complex.I • ∑ i : Fin d,
    (q i : ℂ) • (PiLp.proj 2 (fun _ : Fin d => ℂ) i)

private theorem fourierPhase_apply {d : ℕ} (q : RealLog d) (z : ComplexLog d) :
    FourierPhase q z = Complex.I*∑ i, (q i:ℂ)*z i := by
  simp only [FourierPhase,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply,
    PiLp.proj_apply,smul_eq_mul]

theorem continuous_fourierPhase {d : ℕ} : Continuous (FourierPhase (d := d)) := by
  let f (q : RealLog d) : ComplexLog d →L[ℂ] ℂ :=
    ∑ i : Fin d, (q i : ℂ) • (PiLp.proj 2 (fun _ : Fin d => ℂ) i : ComplexLog d →L[ℂ] ℂ)
  have hf : Continuous f :=
    continuous_finset_sum _ (fun i _ =>
      (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i)).smul continuous_const)
  exact hf.const_smul Complex.I

private theorem fourierPhase_re {d : ℕ} (q : RealLog d) (z : ComplexLog d) :
    (FourierPhase q z).re = -(inner ℝ q (logIm z)) := by
  rw [fourierPhase_apply,Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub]
  rw [PiLp.inner_apply]
  congr 1
  rw [Complex.im_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,add_zero,
    logIm]
  rw [RCLike.inner_apply]
  simp [mul_comm]

private theorem fourierPhase_norm {d : ℕ} (q : RealLog d) :
    ‖FourierPhase q‖ ≤ (d:ℝ)*‖q‖ := by
  rw [FourierPhase,norm_smul,Complex.norm_I,one_mul]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin d, ‖q‖ := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_smul,Complex.norm_real]
      have hp : ‖(PiLp.proj 2 (fun _ : Fin d => ℂ) i : ComplexLog d →L[ℂ] ℂ)‖ ≤ 1 := by
        apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
        intro z
        simpa only [PiLp.proj_apply,one_mul] using PiLp.norm_apply_le z i
      exact (mul_le_mul (PiLp.norm_apply_le q i) hp (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_one _)
    _ = _ := by simp

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube


open Set Filter MeasureTheory
open scoped RealInnerProductSpace FourierTransform Topology
namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube

section RealSeed
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

def rayHull (B : Set E) : Set E := insert 0 {y | ∃ v ∈ B, ∃ t ∈ Icc (0 : ℝ) 1, y = t • v}

private theorem rayHull_has_ray {B : Set E} {v : E} (hv : v ∈ B) :
    v ∈ rayHull B := Or.inr ⟨v,hv,1,⟨zero_le_one,le_rfl⟩,by simp⟩

theorem rayHull_seg {B : Set E} {v : E} (hv : v ∈ B) (hV : 0 < ‖v‖)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) ‖v‖) :
    t • (‖v‖⁻¹ • v) ∈ rayHull B := by
  refine Or.inr ⟨v,hv,t/‖v‖,⟨div_nonneg ht.1 hV.le,(div_le_one hV).2 ht.2⟩,?_⟩
  rw [smul_smul,div_eq_mul_inv]

theorem integrable_euclideanGaussian : Integrable (fun x : E => Real.exp (-‖x‖^2)) := by
  simpa using TruthMines.Core.Analysis.GaussianIntegral.integrable_exp_neg_mul_norm_sub_sq (E:=E) one_pos 0

def carrierSlice (F : E → E → ℂ) (q x y : E) : ℂ :=
  gaussianFourierCarrier F 1 0 ((2*Real.pi) • q) x y

theorem carrierSlice_norm (F : E → E → ℂ) (q x y : E) :
    ‖carrierSlice F q x y‖ =
      ‖F x y‖ * Real.exp (-‖x‖^2 + ‖y‖^2 + (2*Real.pi)*(inner ℝ q y)) := by
  simp only [carrierSlice,gaussianFourierCarrier_norm,sub_zero,one_mul,real_inner_smul_left]

theorem carrierSlice_integrable {F : E → E → ℂ} (q y : E)
    (hC : Continuous fun x => F x y) {M : ℝ} (hB : ∀ x, ‖F x y‖ ≤ M) :
    Integrable (fun x => carrierSlice F q x y) := by
  let C := M*Real.exp (‖y‖^2+(2*Real.pi)*(inner ℝ q y))
  have hC' : Continuous (fun x => carrierSlice F q x y) := by
    simp only [carrierSlice,gaussianFourierCarrier,gaussianRegularization,gaussianQuadratic]
    fun_prop
  apply (integrable_euclideanGaussian.const_mul C).mono' hC'.aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  rw [carrierSlice_norm,show -‖x‖^2+‖y‖^2+(2*Real.pi)*(inner ℝ q y) =
    (‖y‖^2+(2*Real.pi)*(inner ℝ q y))+(-‖x‖^2) by ring,Real.exp_add]
  apply (mul_le_mul_of_nonneg_right (hB x) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)).trans_eq
  dsimp [C]
  ring

def realRegSeed (F : E → E → ℂ) (x : E) : ℂ :=
  F x 0 * Complex.exp ((-‖x‖^2 : ℝ) : ℂ)

theorem fourier_realRegSeed (F : E → E → ℂ) (q : E) :
    𝓕 (realRegSeed F) q = ∫ x, carrierSlice F q x 0 := by
  rw [Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [realRegSeed,carrierSlice,gaussianFourierCarrier,gaussianRegularization,
    gaussianQuadratic,sub_zero,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),
    inner_zero_right,mul_zero,add_zero,sub_zero,neg_one_mul,real_inner_smul_left,smul_eq_mul,
    Complex.ofReal_neg, Complex.ofReal_mul]
  rw [real_inner_comm q x]
  simp
  ring

private theorem carrier_pairDecay {F : E → E → ℂ} {B : Set E} {M : ℝ} (hM : 0 ≤ M)
    (hBound : ∀ v ∈ rayHull B, ∀ x, ‖F x v‖ ≤ M)
    (q : E) {v : E} (hv : v ∈ B) (hV : 0 < ‖v‖)
    (p : E) :
    ∃ A ≥ 0, ∀ t s : ℝ, s ∈ Icc (0:ℝ) ‖v‖ →
      ‖carrierSlice F q (p+t • (‖v‖⁻¹ • v)) (s • (‖v‖⁻¹ • v))‖ ≤
        A*Real.exp (-(1/2:ℝ)*t^2) := by
  let u : E := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    rw [show u=‖v‖⁻¹ • v from rfl,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hV.le),
      inv_mul_cancel₀ hV.ne']
  let A := M*Real.exp (‖p‖^2+‖v‖^2+(2*Real.pi)*‖q‖*‖v‖)
  refine ⟨A,by dsimp [A]; positivity,?_⟩
  intro t s hs
  change ‖carrierSlice F q (p+t • u) (s • u)‖ ≤ _
  have hT : |t| ≤ ‖p+t•u‖+‖p‖ := by
    have hN := norm_sub_le (p+t•u) p
    rw [show p+t•u-p=t•u by abel,norm_smul,hu,mul_one,Real.norm_eq_abs] at hN
    exact hN
  have hSq : -(‖p+t•u‖^2) ≤ ‖p‖^2-(1/2:ℝ)*t^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg t) hT 2
    rw [sq_abs] at h
    nlinarith [sq_nonneg (‖p+t•u‖-‖p‖)]
  have hS : ‖s•u‖ ≤ ‖v‖ := by rw [norm_smul,hu,mul_one,Real.norm_of_nonneg hs.1]; exact hs.2
  have hSn : ‖s•u‖^2 ≤ ‖v‖^2 := pow_le_pow_left₀ (norm_nonneg _) hS _
  have hi : (inner ℝ q (s•u)) ≤ ‖q‖*‖v‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hS (norm_nonneg _))
  rw [carrierSlice_norm]
  calc
    _ ≤ M*Real.exp (-‖p+t•u‖^2+‖s•u‖^2+(2*Real.pi)*(inner ℝ q (s•u))) :=
      mul_le_mul_of_nonneg_right (hBound _ (rayHull_seg hv hV hs) _) (Real.exp_pos _).le
    _ ≤ M*Real.exp (‖p‖^2+‖v‖^2+(2*Real.pi)*‖q‖*‖v‖+(-(1/2:ℝ)*t^2)) := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hM
      linarith [mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 2*Real.pi)]
    _ = _ := by dsimp [A]; rw [Real.exp_add,← mul_assoc]

/-- One transform, constructed on the real slice with Mathlib's actual
Fourier normalization. Each seed ray supplies its exponential estimate
for this same transform, not a ray-dependent transform. -/
theorem normalized_seed_explicit_fourier_decay (B : Set E) (F : E → E → ℂ)
    {M R : ℝ} (hM : 0 ≤ M) (hRad : ∀ v ∈ B, ‖v‖ ≤ R)
    (hCont : ∀ y ∈ rayHull B, Continuous (fun x => F x y))
    (hF : ∀ y ∈ rayHull B, ∀ x, ‖F x y‖ ≤ M)
    (hHol : ∀ v ∈ B, 0 < ‖v‖ → ∀ p : E, DifferentiableOn ℂ
      (fun z : ℂ => F (p+z.re • (‖v‖⁻¹ • v)) (z.im • (‖v‖⁻¹ • v)))
      {z | z.im ∈ Icc (0:ℝ) ‖v‖}) :
    ∀ q v, v ∈ B →
      ‖𝓕 (realRegSeed F) q‖ ≤
        ((M*Real.exp (R^2))*(∫ x : E, Real.exp (-‖x‖^2)))*Real.exp ((2*Real.pi)*(inner ℝ q v)) := by
  let J : ℝ := ∫ x : E, Real.exp (-‖x‖^2)
  let D := (M*Real.exp (R^2))*J
  intro q v hv
  have h0 : (0:E) ∈ rayHull B := Or.inl rfl
  have hv' := rayHull_has_ray hv
  have hI₀ := carrierSlice_integrable q (0:E) (hCont _ h0) (hF _ h0)
  have hI₁ := carrierSlice_integrable q v (hCont _ hv') (hF _ hv')
  have hEq : (∫ x, carrierSlice F q x (0:E)) = ∫ x, carrierSlice F q x v := by
    by_cases hV : v = 0
    · simp [hV]
    · have hVp : 0 < ‖v‖ := norm_pos_iff.mpr hV
      let u := ‖v‖⁻¹ • v
      have hu : ‖u‖ = 1 := by
        rw [show u=‖v‖⁻¹ • v from rfl,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hVp.le),
          inv_mul_cancel₀ hVp.ne']
      have huv : ‖v‖ • u = v := by
        dsimp only [u]
        rw [smul_smul,mul_inv_cancel₀ hVp.ne',one_smul]
      have haux : Integrable (fun x => carrierSlice F q x (‖v‖ • u)) := by rw [huv]; exact hI₁
      have h := TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.Fubini.multidimensional_gaussian_shift (carrierSlice F q) u hu
        hVp.le (show 0 < (1/2:ℝ) by norm_num) hI₀ haux
        (fun p => gaussianFourierCarrier_hol_line F 1 0 (p:E) ((2*Real.pi) • q) u hu
          (hHol v hv hVp (p:E)))
        (fun p => carrier_pairDecay hM hF q hv hVp (p:E))
      simpa only [huv] using h
  rw [fourier_realRegSeed,hEq]
  refine (norm_integral_le_integral_norm _).trans ?_
  let C := D*Real.exp ((2*Real.pi)*(inner ℝ q v))
  let K := M*Real.exp (R^2+(2*Real.pi)*(inner ℝ q v))
  have he : C = K*J := by dsimp [C,D,K]; rw [Real.exp_add]; ring
  change _ ≤ C
  rw [he,← integral_const_mul]
  apply integral_mono hI₁.norm (integrable_euclideanGaussian.const_mul K)
  intro x
  change ‖carrierSlice F q x v‖ ≤ K*Real.exp (-‖x‖^2)
  rw [carrierSlice_norm]
  calc
    _ ≤ M*Real.exp (-‖x‖^2+‖v‖^2+(2*Real.pi)*(inner ℝ q v)) :=
      mul_le_mul_of_nonneg_right (hF _ hv' _) (Real.exp_pos _).le
    _ ≤ M*Real.exp ((R^2+(2*Real.pi)*(inner ℝ q v))+(-‖x‖^2)) := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hM
      have hs := pow_le_pow_left₀ (norm_nonneg v) (hRad v hv) 2
      linarith
    _ = _ := by dsimp [K]; rw [Real.exp_add,← mul_assoc]

theorem bounded_real_seed_fourier_decay (B : Set E) (F : E → E → ℂ)
    {M R : ℝ} (hM : 0 ≤ M) (hR : 0 ≤ R) (hRad : ∀ v ∈ B, ‖v‖ ≤ R)
    (hCont : ∀ y ∈ rayHull B, Continuous (fun x => F x y))
    (hF : ∀ y ∈ rayHull B, ∀ x, ‖F x y‖ ≤ M)
    (hHol : ∀ v ∈ B, 0 < ‖v‖ → ∀ p : E, DifferentiableOn ℂ
      (fun z : ℂ => F (p+z.re • (‖v‖⁻¹ • v)) (z.im • (‖v‖⁻¹ • v)))
      {z | z.im ∈ Icc (0:ℝ) ‖v‖}) :
    ∃ D ≥ 0, ∀ q v, v ∈ B →
      ‖𝓕 (realRegSeed F) q‖ ≤ D*Real.exp ((2*Real.pi)*(inner ℝ q v)) := by
  let J : ℝ := ∫ x : E, Real.exp (-‖x‖^2)
  let D := (M*Real.exp (R^2))*J
  have hJ : 0 ≤ J := integral_nonneg fun _ => (Real.exp_pos _).le
  exact ⟨D,mul_nonneg (mul_nonneg hM (Real.exp_pos _).le) hJ,
    normalized_seed_explicit_fourier_decay B F hM hRad hCont hF hHol⟩

end RealSeed
end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube


open Set Filter MeasureTheory Complex
open scoped RealInnerProductSpace BigOperators FourierTransform Topology
namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube

def ofRealLog {d : ℕ} (x : RealLog d) : ComplexLog d :=
  WithLp.toLp 2 (fun i => (x i : ℂ))

def scaledFourierPhase {d : ℕ} (q : RealLog d) : ComplexLog d →L[ℂ] ℂ :=
  ((2*Real.pi : ℝ):ℂ) • FourierPhase q

theorem scaledFourierPhase_re {d : ℕ} (q : RealLog d) (z : ComplexLog d) :
    (scaledFourierPhase q z).re = -(2*Real.pi)*(inner ℝ q (logIm z)) := by
  rw [scaledFourierPhase,ContinuousLinearMap.smul_apply,smul_eq_mul,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,fourierPhase_re,mul_neg,neg_mul]

theorem scaledFourierPhase_norm {d : ℕ} (q : RealLog d) :
    ‖scaledFourierPhase q‖ ≤ (2*Real.pi*(d:ℝ))*‖q‖ := by
  have hπ : 0 ≤ 2*Real.pi := mul_nonneg (by norm_num) Real.pi_pos.le
  rw [scaledFourierPhase,norm_smul,Complex.norm_real,Real.norm_of_nonneg hπ]
  exact (mul_le_mul_of_nonneg_left (fourierPhase_norm q) hπ).trans_eq (mul_assoc _ _ _).symm

theorem log_frequency_margin {d : ℕ} (B : Set (RealLog d)) (f : RealLog d → ℂ)
    {M : ℝ} (hM : 0 ≤ M) (hB : ∀ q v, v ∈ B → ‖f q‖ ≤ M*Real.exp ((2*Real.pi)*inner ℝ q v))
    {y : RealLog d} (hy : y ∈ interior (convexHull ℝ B)) :
    ∃ δ > 0, ∀ q, ‖f q‖ * Real.exp (-(2*Real.pi)*inner ℝ q y) ≤
      M*Real.exp (-(δ*‖q‖)) := by
  obtain ⟨r,hr,hrB⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy)
  have hR : Metric.ball y (2*(r/2)) ⊆ convexHull ℝ B := by
    rw [show 2*(r/2)=r by ring]
    exact hrB
  refine ⟨2*Real.pi*(r/2),by positivity,?_⟩
  intro q
  obtain ⟨v,hv,hq⟩ := select_decay_slice (show 0 < r/2 by positivity) hR q
  calc
    _ ≤ (M*Real.exp ((2*Real.pi)*inner ℝ q v))*Real.exp (-(2*Real.pi)*inner ℝ q y) :=
      mul_le_mul_of_nonneg_right (hB q v hv) (Real.exp_pos _).le
    _ = M*Real.exp ((2*Real.pi)*(inner ℝ q v-inner ℝ q y)) := by
      rw [mul_assoc,← Real.exp_add]
      congr 2
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hM
      have h := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 2*Real.pi)
      convert h using 1 <;> ring

theorem scaled_inverse_real {d : ℕ} (f : RealLog d → ℂ) (x : RealLog d) :
    (∫ q : RealLog d, f q*Complex.exp (scaledFourierPhase q (ofRealLog x))) = 𝓕⁻ f x := by
  rw [Real.fourierInv_eq']
  apply integral_congr_ae
  filter_upwards [] with q
  simp only [smul_eq_mul]
  rw [mul_comm (f q)]
  congr 1
  have h : (∑ i : Fin d, (q i:ℂ)*((ofRealLog x) i)) = ((inner ℝ q x:ℝ):ℂ) := by
    rw [PiLp.inner_apply,Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    change (q i:ℂ)*(x i:ℂ) = ((inner ℝ (q i) (x i):ℝ):ℂ)
    rw [RCLike.inner_apply]
    simp [mul_comm]
  rw [scaledFourierPhase,ContinuousLinearMap.smul_apply,smul_eq_mul,fourierPhase_apply,h]
  push_cast
  ring

def complexGaussianInverse {d : ℕ} (z : ComplexLog d) : ℂ :=
  Complex.exp (∑ i, (z i)^2)

theorem complexGaussianInverse_real {d : ℕ} (x : RealLog d) :
    complexGaussianInverse (ofRealLog x) = Complex.exp ((‖x‖^2 : ℝ):ℂ) := by
  unfold complexGaussianInverse
  congr 1
  rw [EuclideanSpace.real_norm_sq_eq,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (x i:ℂ)^2 = (((x i)^2 : ℝ):ℂ)
  push_cast
  rfl


end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube
