module

public import TruthMines.Core.Probability.LogConcavity.LogSobolev
public import Mathlib.Probability.Moments.SubGaussian
import all TruthMines.Core.Probability.LogConcavity.Variance
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Herbst concentration for uniformly convex Gibbs measures

Apply the exponential logarithmic Sobolev inequality to every real tilt
of an observable, integrate the resulting differential inequality for
its cumulant generating function from zero, and use Mathlib's native
subgaussian moment-generating-function predicate.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ProbabilityTheory Topology

noncomputable section

namespace TruthMines.Core.Probability.LogConcavity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem herbst_cgf_differential {V f : E → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hVc : Continuous V) (hV : StrongConvexOn univ ρ V)
    (hf : Differentiable ℝ f) {K M : ℝ≥0}
    (hK : LipschitzWith K (fderiv ℝ f)) (hM : ∀ x, ‖fderiv ℝ f x‖ ≤ M)
    [IsProbabilityMeasure (expPotentialMeasure V)]
    (hExp : ∀ t : ℝ, Integrable (fun x ↦ Real.exp (t * f x)) (expPotentialMeasure V))
    (t : ℝ) :
    t * deriv (cgf f (expPotentialMeasure V)) t - cgf f (expPotentialMeasure V) t ≤
      t ^ 2 * (M : ℝ) ^ 2 / (2 * ρ) := by
  let μ := expPotentialMeasure V
  let g (x : E) := t * f x
  let K' := ‖t‖₊ * K
  let M' := ‖t‖₊ * M
  have hg : Differentiable ℝ g := hf.const_mul _
  have he : fderiv ℝ g = fun x ↦ t • fderiv ℝ f x :=
    funext fun x ↦ ((hf x).hasFDerivAt.const_mul t).fderiv
  have hK' : LipschitzWith K' (fderiv ℝ g) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [he, dist_eq_norm, ← smul_sub, norm_smul]
    change ‖t‖ * ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ (‖t‖ * (K : ℝ)) * dist x y
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using hK.dist_le_mul x y) (norm_nonneg _)
  have hM' (x : E) : ‖fderiv ℝ g x‖ ≤ M' := by
    rw [he, norm_smul]
    exact mul_le_mul_of_nonneg_left (hM x) (norm_nonneg _)
  have hExp' (s : ℝ) : Integrable (fun x ↦ Real.exp (s * g x)) μ := by
    simpa only [g, ← mul_assoc] using hExp (s * t)
  have h := logSobolev_cgf hρ hVc hV hg hK' hM' hExp'
  have htilt : IsProbabilityMeasure (μ.tilted g) := isProbabilityMeasure_tilted (by simpa using hExp' 1)
  have hb : (∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂μ.tilted g) ≤ (M' : ℝ) ^ 2 := by
    have h' : (∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂μ.tilted g) ≤
        ∫ _ : E, (M' : ℝ) ^ 2 ∂μ.tilted g :=
      integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _) (integrable_const _)
        (Eventually.of_forall fun x ↦ pow_le_pow_left₀ (norm_nonneg _) (hM' x) _)
    simpa using h'
  have hcgf : cgf g μ = fun s ↦ cgf f μ (t * s) := by
    funext s
    simp only [cgf, g, mgf_const_mul]
  have hInt : t ∈ interior (integrableExpSet f μ) := by
    rw [integrableExpSet_eq_univ_of_all hExp, interior_univ]
    trivial
  have hd := (analyticAt_cgf hInt).differentiableAt.hasDerivAt
  have hdt : HasDerivAt (fun s : ℝ ↦ t * s) t 1 := by
    simpa only [mul_one, id_eq] using (hasDerivAt_id (1 : ℝ)).const_mul t
  have hdc := HasDerivAt.comp_of_eq (x := (1 : ℝ)) hd hdt (by simp)
  have hder : deriv (cgf g μ) 1 = deriv (cgf f μ) t * t := by
    rw [hcgf]
    exact hdc.deriv
  have hc : cgf g μ 1 = cgf f μ t := by simp [hcgf]
  change deriv (cgf g μ) 1 - cgf g μ 1 ≤ (∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂μ.tilted g) / (2 * ρ) at h
  rw [hder, hc, mul_comm (deriv (cgf f μ) t)] at h
  refine h.trans ((div_le_div_of_nonneg_right hb (by positivity)).trans_eq ?_)
  change (‖t‖ * (M : ℝ)) ^ 2 / (2 * ρ) = _
  rw [mul_pow, Real.norm_eq_abs, sq_abs]

private theorem herbst_cgf_positive {V f : E → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hVc : Continuous V) (hV : StrongConvexOn univ ρ V)
    (hf : Differentiable ℝ f) {K M : ℝ≥0}
    (hK : LipschitzWith K (fderiv ℝ f)) (hM : ∀ x, ‖fderiv ℝ f x‖ ≤ M)
    [IsProbabilityMeasure (expPotentialMeasure V)]
    (hExp : ∀ t : ℝ, Integrable (fun x ↦ Real.exp (t * f x)) (expPotentialMeasure V))
    {t : ℝ} (ht : 0 < t) :
    cgf f (expPotentialMeasure V) t - t * (∫ x, f x ∂expPotentialMeasure V) ≤
      (M : ℝ) ^ 2 * t ^ 2 / (2 * ρ) := by
  let μ := expPotentialMeasure V
  let c := (M : ℝ) ^ 2 / (2 * ρ)
  let F (s : ℝ) := c * s - cgf f μ s / s
  have hder (s : ℝ) (hs : 0 < s) :
      HasDerivAt F (c - (deriv (cgf f μ) s * s - cgf f μ s) / s ^ 2) s := by
    have hInt : s ∈ interior (integrableExpSet f μ) := by
      rw [integrableExpSet_eq_univ_of_all hExp, interior_univ]
      trivial
    have h := (analyticAt_cgf hInt).differentiableAt.hasDerivAt
    have hh := (((hasDerivAt_id s).const_mul c).sub (h.div (hasDerivAt_id s) hs.ne'))
    simp only [id_eq, mul_one] at hh
    exact hh.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hm : MonotoneOn F (Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
    · exact fun s hs ↦ (hder s hs).continuousAt.continuousWithinAt
    · rw [interior_Ioi]
      exact fun s hs ↦ (hder s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]
      intro s hs
      rw [(hder s hs).deriv, sub_nonneg]
      apply (div_le_iff₀ (sq_pos_of_pos hs)).mpr
      have h := herbst_cgf_differential hρ hVc hV hf hK hM hExp s
      rw [mul_comm (deriv (cgf f μ) s), show c * s ^ 2 = s ^ 2 * (M : ℝ) ^ 2 / (2 * ρ) by dsimp only [c]; ring]
      exact h
  have hlin := cgf_linear_limit hExp
  have hzero : Tendsto (fun s : ℝ ↦ c * s) (𝓝[>] 0) (𝓝 0) := by
    have hh : Continuous (fun s : ℝ ↦ c * s) := continuous_const.mul continuous_id
    simpa only [mul_zero] using (hh.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hlim : Tendsto F (𝓝[>] 0) (𝓝 (-(∫ x, f x ∂μ))) := by
    simpa only [zero_sub] using hzero.sub hlin
  have hle : -(∫ x, f x ∂μ) ≤ F t := by
    apply le_of_tendsto hlim
    have hp : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
    have hlt : ∀ᶠ s : ℝ in 𝓝[>] 0, s < t :=
      (eventually_lt_nhds ht).filter_mono nhdsWithin_le_nhds
    filter_upwards [hp, hlt] with s hs hst
    exact hm hs ht hst.le
  change -(∫ x, f x ∂μ) ≤ c * t - cgf f μ t / t at hle
  have h' := (div_le_iff₀ ht).mp (show cgf f μ t / t ≤ c * t + ∫ x, f x ∂μ by linarith)
  calc
    _ ≤ c * t ^ 2 := by linarith only [h', show (c * t + ∫ x, f x ∂μ) * t = c * t ^ 2 + t * (∫ x, f x ∂μ) by ring]
    _ = _ := by dsimp only [c]; ring

/-- The Herbst cumulant bound for both positive and negative real tilts of
a genuine normalized strongly convex Boltzmann law. -/
theorem herbst_cgf {V f : E → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hVc : Continuous V) (hV : StrongConvexOn univ ρ V)
    (hf : Differentiable ℝ f) {K M : ℝ≥0}
    (hK : LipschitzWith K (fderiv ℝ f)) (hM : ∀ x, ‖fderiv ℝ f x‖ ≤ M)
    [IsProbabilityMeasure (expPotentialMeasure V)]
    (hExp : ∀ t : ℝ, Integrable (fun x ↦ Real.exp (t * f x)) (expPotentialMeasure V))
    (t : ℝ) :
    cgf f (expPotentialMeasure V) t - t * (∫ x, f x ∂expPotentialMeasure V) ≤
      (M : ℝ) ^ 2 * t ^ 2 / (2 * ρ) := by
  rcases lt_trichotomy 0 t with hp | hz | hn
  · exact herbst_cgf_positive hρ hVc hV hf hK hM hExp hp
  · subst t; simp [cgf_zero]
  · have he : fderiv ℝ (-f) = fun x ↦ -fderiv ℝ f x :=
      funext fun x ↦ (hf x).hasFDerivAt.neg.fderiv
    have hK' : LipschitzWith K (fderiv ℝ (-f)) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [he, dist_neg_neg]
      exact hK.dist_le_mul x y
    have hM' (x : E) : ‖fderiv ℝ (-f) x‖ ≤ M := by rw [he, norm_neg]; exact hM x
    have hExp' (s : ℝ) : Integrable (fun x ↦ Real.exp (s * (-f) x)) (expPotentialMeasure V) := by
      simpa only [Pi.neg_apply, mul_neg, neg_mul] using hExp (-s)
    have h := herbst_cgf_positive hρ hVc hV hf.neg hK' hM' hExp' (neg_pos.mpr hn)
    simpa only [cgf_neg, neg_neg, Pi.neg_apply, integral_neg, neg_mul_neg, even_two.neg_pow] using h

/-- A centered observable with gradient bound `M` has a genuine
subgaussian MGF with variance proxy `M²/ρ` under the normalized Gibbs law.
This is the actual Mathlib predicate, including all real exponential
moments. No concentration or moment hypothesis is assumed. -/
theorem herbst_subgaussian {V f : E → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hVc : Continuous V) (hV : StrongConvexOn univ ρ V) (hD : DifferentiableAt ℝ V 0)
    (hf : Differentiable ℝ f) {K M : ℝ≥0}
    (hK : LipschitzWith K (fderiv ℝ f)) (hM : ∀ x, ‖fderiv ℝ f x‖ ≤ M) :
    let μ := (volume : Measure E).tilted (fun x ↦ -V x)
    HasSubgaussianMGF (fun x ↦ f x - ∫ y, f y ∂μ) (((M : ℝ) ^ 2 / ρ).toNNReal) μ := by
  let W (x : E) := V x + Real.log (∫ y, Real.exp (-V y))
  have hWc : Continuous W := hVc.add continuous_const
  have hWD : DifferentiableAt ℝ W 0 := hD.add_const _
  have hW : StrongConvexOn univ ρ W := by
    obtain ⟨_, hcv⟩ := hV
    refine ⟨convex_univ, ?_⟩
    intro x hx y hy a b ha hb hab
    have h := hcv hx hy ha hb hab
    simp only [W, smul_eq_mul] at h ⊢
    have he : a * Real.log (∫ y, Real.exp (-V y)) + b * Real.log (∫ y, Real.exp (-V y)) =
        Real.log (∫ y, Real.exp (-V y)) := by rw [← add_mul, hab, one_mul]
    linarith only [h, he]
  have hi := strongConvex_integrable_density hρ hVc hV hD
  have he : (volume : Measure E).tilted (fun x ↦ -V x) = expPotentialMeasure W :=
    tilted_eq_expPotentialMeasure_shift hi
  have : IsProbabilityMeasure (expPotentialMeasure W) := by rw [← he]; exact isProbabilityMeasure_tilted hi
  let μ := expPotentialMeasure W
  let a := ∫ y, f y ∂μ
  change HasSubgaussianMGF (fun x ↦ f x - ∫ y, f y ∂((volume : Measure E).tilted (fun x ↦ -V x)))
    (((M : ℝ) ^ 2 / ρ).toNNReal) ((volume : Measure E).tilted (fun x ↦ -V x))
  rw [he]
  have hExp := strongConvex_integrable_exp_tilt hρ hWc hW hWD hf hM
  have hexp (t : ℝ) (x : E) : Real.exp (t * (f x - a)) =
      Real.exp (-(t * a)) * Real.exp (t * f x) := by rw [mul_sub, sub_eq_neg_add, Real.exp_add]
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · simp_rw [show (∫ y, f y ∂expPotentialMeasure W) = a from rfl, hexp]
    exact (hExp t).const_mul _
  · have h := herbst_cgf hρ hWc hW hf hK hM hExp t
    have hmgf : 0 < mgf f μ t := mgf_pos (hExp t)
    have hm : mgf (fun x ↦ f x - a) μ t = Real.exp (-(t * a)) * mgf f μ t := by
      simp_rw [mgf, hexp, integral_const_mul]
    change mgf (fun x ↦ f x - a) μ t ≤ Real.exp ((_ : ℝ≥0) * t ^ 2 / 2)
    rw [hm, ← Real.exp_log hmgf, ← Real.exp_add, ← sub_eq_neg_add]
    apply Real.exp_le_exp.mpr
    change cgf f μ t - t * a ≤ (↑(((M : ℝ) ^ 2 / ρ).toNNReal) : ℝ) * t ^ 2 / 2
    rw [Real.coe_toNNReal _ (by positivity)]
    convert h using 1
    ring

end TruthMines.Core.Probability.LogConcavity
