module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import TruthMines.Results.BlochAndLandauConstants.Definitions

/-!
# Bonk's Sharp Distortion Theorem for Normalized Bloch Derivatives

Proves Bonk's sharp real-part distortion inequality (Bonk, *Proc. Amer. Math. Soc.* 110, 1990):
for every `f` in the normalized Bloch derivative class `IsNormalizedBlochDeriv f` and every
`z ∈ Metric.ball (0 : ℂ) (1 / Real.sqrt 3)`,
$$\operatorname{Re} f(z) \ge \frac{1 - \sqrt{3}\|z\|}{(1 - \|z\|/\sqrt{3})^3} > 0.$$

The proof is completely self-contained and uses the horodisk parametrization
$z(\zeta) = \frac{\sqrt{3}}{4}(1 + \zeta)$ on $|\zeta| \le 1$, where the boundary algebraic
identity $1 - \|z(\zeta)\|^2 = \|(3 - \zeta)/4\|^2 = \frac{5 - 3\operatorname{Re}\zeta}{8}$ on
$\|\zeta\| = 1$ allows applying the Maximum Modulus Principle to
$H(\zeta) = f(z(\zeta))\bigl(\frac{3 - \zeta}{4}\bigr)^2$, followed by a boundary Julia–Carathéodory
slope inequality at $\zeta = -1$ derived directly from the centered Schwarz lemma.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.BlochAndLandauConstants

open Metric Set Filter

lemma complex_norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

/-- `IsNormalizedBlochDeriv` is invariant under unit-circle rotations `z ↦ f (u * z)`. -/
theorem IsNormalizedBlochDeriv.rotate {f : ℂ → ℂ} (hf : IsNormalizedBlochDeriv f)
    {u : ℂ} (hu : ‖u‖ = 1) :
    IsNormalizedBlochDeriv (fun z => f (u * z)) where
  differentiableOn := by
    refine hf.differentiableOn.comp (differentiableOn_id.const_mul u) ?_
    intro z hz
    simp only [mem_ball, dist_zero_right, norm_mul, hu, one_mul] at hz ⊢
    exact hz
  map_zero := by simp [hf.map_zero]
  hyperbolic_bound := by
    intro z hz
    have huz : u * z ∈ ball (0 : ℂ) 1 := by
      simp only [mem_ball, dist_zero_right, norm_mul, hu, one_mul] at hz ⊢
      exact hz
    have h := hf.hyperbolic_bound (u * z) huz
    simpa [norm_mul, hu] using h

/-- Every normalized Bloch derivative `f` satisfies `deriv f 0 = 0`, because `(1 - ‖z‖^2)‖f z‖`
attains its maximum value `1` at `z = 0`. -/
theorem IsNormalizedBlochDeriv.deriv_zero {f : ℂ → ℂ} (hf : IsNormalizedBlochDeriv f) :
    deriv f 0 = 0 := by
  set d := deriv f 0
  by_contra hd
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd
  let u : ℂ := ((‖d‖⁻¹ : ℝ) : ℂ) * star d
  have hu_norm : ‖u‖ = 1 := by
    change ‖((‖d‖⁻¹ : ℝ) : ℂ) * star d‖ = 1
    rw [norm_mul, Complex.norm_real, norm_star, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le),
      inv_mul_cancel₀ hd_pos.ne']
  have hdu_re : (u * d).re = ‖d‖ := by
    have hsq : d.re * d.re + d.im * d.im = ‖d‖ ^ 2 := by
      linarith [complex_norm_sq_eq d]
    change ((((‖d‖⁻¹ : ℝ) : ℂ) * star d) * d).re = ‖d‖
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im, zero_mul, sub_zero, add_zero]
    calc (‖d‖⁻¹ * d.re) * d.re - (‖d‖⁻¹ * -d.im) * d.im
        = ‖d‖⁻¹ * (d.re * d.re + d.im * d.im) := by ring
      _ = ‖d‖⁻¹ * ‖d‖ ^ 2 := by rw [hsq]
      _ = ‖d‖ := by field_simp [hd_pos.ne']
  have hf0_at : HasDerivAt f d 0 :=
    (hf.differentiableOn.differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt
  have h0u : ((0 : ℝ) : ℂ) * u = 0 := by simp
  have hf0 : HasDerivAt f d (((0 : ℝ) : ℂ) * u) := h0u.symm ▸ hf0_at
  let γ : ℝ → ℝ := fun r => (f ((r : ℂ) * u)).re
  have hlin : HasDerivAt (fun r : ℝ => (r : ℂ) * u) u 0 := by
    have h1 := (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const u
    have heq : Complex.ofRealCLM 1 * u = u := by simp
    rw [heq] at h1
    exact h1
  have hcompC : HasDerivAt (fun r : ℝ => f ((r : ℂ) * u)) (u * d) 0 := by
    have hc := (hf0.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt (0 : ℝ) hlin
    change HasDerivAt (f ∘ fun r : ℝ => (r : ℂ) * u) ((ContinuousLinearMap.toSpanSingleton ℂ d) u) 0 at hc
    rw [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at hc
    exact hc
  have hγ : HasDerivAt γ (u * d).re 0 := by
    have hc := (Complex.reCLM.hasFDerivAt (x := f (((0 : ℝ) : ℂ) * u))).comp_hasDerivAt
      (0 : ℝ) hcompC
    exact hc
  have hγ0 : γ 0 = 1 := by simp [γ, hf.map_zero]
  have hslope_le : slope γ 0 ≤ᶠ[nhdsWithin (0 : ℝ) (Ioi 0)] (fun r : ℝ => r / (1 - r ^ 2)) := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with r hr
    rcases hr with ⟨hr0, hr1⟩
    have hmem : (r : ℂ) * u ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr0.le, hu_norm, mul_one]
      exact hr1
    have hb := hf.hyperbolic_bound ((r : ℂ) * u) hmem
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, hu_norm, mul_one] at hb
    have h1mr2 : 0 < 1 - r ^ 2 := by nlinarith
    have hre_le : γ r ≤ 1 / (1 - r ^ 2) := by
      have h1 : (1 - r ^ 2) * γ r ≤ 1 :=
        (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) h1mr2.le).trans hb
      exact (le_div_iff₀' h1mr2).mpr h1
    rw [slope_def_field, hγ0, sub_zero]
    calc (γ r - 1) / r ≤ (1 / (1 - r ^ 2) - 1) / r :=
          div_le_div_of_nonneg_right (sub_le_sub_right hre_le 1) hr0.le
      _ = r / (1 - r ^ 2) := by field_simp [hr0.ne', h1mr2.ne']; ring
  have htend_rhs : Tendsto (fun r : ℝ => r / (1 - r ^ 2)) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have hcont : ContinuousAt (fun r : ℝ => r / (1 - r ^ 2)) 0 := by
      refine ContinuousAt.div continuousAt_id ?_ (by norm_num)
      exact continuousAt_const.sub (continuousAt_id.pow 2)
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have htend_lhs : Tendsto (slope γ 0) (nhdsWithin 0 (Ioi 0)) (nhds (u * d).re) :=
    hγ.tendsto_slope.mono_left (nhdsWithin_mono 0 fun _ hx => ne_of_gt hx)
  have hle : (u * d).re ≤ 0 :=
    le_of_tendsto_of_tendsto htend_lhs htend_rhs hslope_le
  linarith

/-- Horodisk map $z(\zeta) = \frac{\sqrt{3}}{4}(1 + \zeta)$ sending $\overline{\mathbb{D}}$ strictly
inside the unit disk $\mathbb{D}$. -/
noncomputable def bonkSubdisk (ζ : ℂ) : ℂ :=
  ((Real.sqrt 3 / 4 : ℝ) : ℂ) * (1 + ζ)

/-- Auxiliary bounded holomorphic function $H(\zeta) = f(z(\zeta))\bigl(\frac{3 - \zeta}{4}\bigr)^2$. -/
noncomputable def bonkAux (f : ℂ → ℂ) (ζ : ℂ) : ℂ :=
  f (bonkSubdisk ζ) * ((3 - ζ) / 4) ^ 2

private lemma sqrt_three_lt_seven_fourths : Real.sqrt 3 < 7 / 4 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

private lemma bonkSubdisk_mem_unit_ball {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) (6 / 5)) :
    bonkSubdisk ζ ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball, dist_zero_right] at hζ ⊢
  unfold bonkSubdisk
  have hs3_nonneg : 0 ≤ Real.sqrt 3 / 4 := by positivity
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs3_nonneg]
  have h1 : ‖1 + ζ‖ ≤ 1 + ‖ζ‖ := by simpa using norm_add_le (1 : ℂ) ζ
  have hs3 : Real.sqrt 3 < 7 / 4 := sqrt_three_lt_seven_fourths
  nlinarith

private lemma bonkAux_differentiableOn {f : ℂ → ℂ} (hf : IsNormalizedBlochDeriv f) :
    DifferentiableOn ℂ (bonkAux f) (ball 0 (6 / 5)) := by
  have hsub : Differentiable ℂ bonkSubdisk :=
    (differentiable_const (1 : ℂ) |>.add differentiable_id).const_mul _
  have hf_comp : DifferentiableOn ℂ (fun ζ => f (bonkSubdisk ζ)) (ball 0 (6 / 5)) :=
    hf.differentiableOn.comp hsub.differentiableOn (fun _ hz => bonkSubdisk_mem_unit_ball hz)
  have hpoly : Differentiable ℂ (fun ζ : ℂ => ((3 - ζ) / 4) ^ 2) :=
    (((differentiable_const (3 : ℂ)).sub differentiable_id).div_const 4).pow 2
  exact hf_comp.mul hpoly.differentiableOn

private lemma bonkAux_norm_le_one {f : ℂ → ℂ} (hf : IsNormalizedBlochDeriv f)
    {ζ : ℂ} (hζ : ζ ∈ closedBall (0 : ℂ) 1) :
    ‖bonkAux f ζ‖ ≤ 1 := by
  have hsub_cl : closedBall (0 : ℂ) 1 ⊆ ball (0 : ℂ) (6 / 5) :=
    closedBall_subset_ball (by norm_num)
  have hdiff : DiffContOnCl ℂ (bonkAux f) (ball (0 : ℂ) 1) :=
    ((bonkAux_differentiableOn hf).mono (by
      rw [closure_ball (0 : ℂ) one_ne_zero]
      exact hsub_cl)).diffContOnCl
  have hfront : ∀ w ∈ frontier (ball (0 : ℂ) 1), ‖bonkAux f w‖ ≤ 1 := by
    rw [frontier_ball (0 : ℂ) one_ne_zero]
    intro w hw
    rw [mem_sphere_zero_iff_norm] at hw
    have hw_sq : w.re ^ 2 + w.im ^ 2 = 1 := by
      have h1 := complex_norm_sq_eq w
      rw [hw] at h1
      linarith
    have hs3_sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hz_sq : ‖bonkSubdisk w‖ ^ 2 = (3 + 3 * w.re) / 8 := by
      rw [complex_norm_sq_eq]
      unfold bonkSubdisk
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, zero_mul, sub_zero,
        zero_add, add_zero]
      calc (Real.sqrt 3 / 4 * (1 + w.re)) ^ 2 + (Real.sqrt 3 / 4 * w.im) ^ 2
          = ((Real.sqrt 3) ^ 2 / 16) * ((1 + w.re) ^ 2 + w.im ^ 2) := by ring
        _ = (3 / 16) * ((1 + w.re) ^ 2 + w.im ^ 2) := by rw [hs3_sq]
        _ = (3 + 3 * w.re) / 8 := by linarith [hw_sq]
    have hfac_sq : ‖(3 - w) / 4‖ ^ 2 = 1 - ‖bonkSubdisk w‖ ^ 2 := by
      rw [hz_sq, complex_norm_sq_eq]
      have hre : ((3 - w) / 4).re = (3 - w.re) / 4 := by
        change ((3 - w) * (4⁻¹ : ℂ)).re = (3 - w.re) / 4
        simp [div_eq_mul_inv]
      have him : ((3 - w) / 4).im = -w.im / 4 := by
        change ((3 - w) * (4⁻¹ : ℂ)).im = -w.im / 4
        simp [div_eq_mul_inv]
      rw [hre, him]
      linarith [hw_sq]
    unfold bonkAux
    rw [norm_mul, norm_pow, hfac_sq, mul_comm]
    exact hf.hyperbolic_bound (bonkSubdisk w)
      (bonkSubdisk_mem_unit_ball (hsub_cl (sphere_subset_closedBall (by rwa [mem_sphere_zero_iff_norm]))))
  have hcl : ζ ∈ closure (ball (0 : ℂ) 1) := by
    rwa [closure_ball (0 : ℂ) one_ne_zero]
  exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdiff hfront hcl

private lemma bonkAux_hasDerivAt_neg_one {f : ℂ → ℂ} (hf : IsNormalizedBlochDeriv f) :
    HasDerivAt (bonkAux f) (-1 / 2 : ℂ) (-1 : ℂ) := by
  have hsub_val : bonkSubdisk (-1 : ℂ) = 0 := by simp [bonkSubdisk]
  have hsub_d : HasDerivAt bonkSubdisk ((Real.sqrt 3 / 4 : ℝ) : ℂ) (-1 : ℂ) := by
    unfold bonkSubdisk
    have h1 := ((hasDerivAt_id (-1 : ℂ)).const_add 1).const_mul ((Real.sqrt 3 / 4 : ℝ) : ℂ)
    rw [mul_one] at h1
    exact h1
  have hf_d : HasDerivAt f 0 (bonkSubdisk (-1 : ℂ)) := by
    rw [hsub_val]
    have h0 := (hf.differentiableOn.differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt
    rwa [hf.deriv_zero] at h0
  have hcomp_d : HasDerivAt (f ∘ bonkSubdisk) 0 (-1 : ℂ) := by
    have hc := hf_d.comp (-1 : ℂ) hsub_d
    rw [zero_mul] at hc
    exact hc
  have hlin_d : HasDerivAt (fun ζ : ℂ => (3 - ζ) / 4) (-1 / 4 : ℂ) (-1 : ℂ) := by
    convert ((hasDerivAt_id (-1 : ℂ)).const_sub 3).div_const 4 using 1
    norm_num
  have hpoly_d : HasDerivAt (fun ζ : ℂ => ((3 - ζ) / 4) ^ 2) (-1 / 2 : ℂ) (-1 : ℂ) := by
    convert hlin_d.pow 2 using 1
    norm_num
  have hprod : HasDerivAt (fun ζ => (f ∘ bonkSubdisk) ζ * ((3 - ζ) / 4) ^ 2)
      (0 * ((3 - (-1 : ℂ)) / 4) ^ 2 + (f ∘ bonkSubdisk) (-1 : ℂ) * (-1 / 2 : ℂ)) (-1 : ℂ) :=
    hcomp_d.mul hpoly_d
  change HasDerivAt (fun ζ => (f ∘ bonkSubdisk) ζ * ((3 - ζ) / 4) ^ 2) (-1 / 2 : ℂ) (-1 : ℂ)
  convert hprod using 1
  simp only [Function.comp_apply, hsub_val, hf.map_zero]
  norm_num

private lemma bonkAux_re_ge_on_real {f : ℂ → ℂ} (hf : IsNormalizedBlochDeriv f)
    {t : ℝ} (ht_gt : -1 < t) (ht_lt : t < 1) :
    (1 - 3 * t) / (3 - t) ≤ (bonkAux f (t : ℂ)).re := by
  let φ : ℂ → ℂ := fun w => (w + (t : ℂ)) / (1 + (t : ℂ) * w)
  have hφ_denom : ∀ {w : ℂ}, ‖w‖ ≤ 1 → 1 + (t : ℂ) * w ≠ 0 := by
    intro w hw hzero
    have habs : |t| < 1 := abs_lt.mpr ⟨ht_gt, ht_lt⟩
    have h1 : ‖(t : ℂ) * w‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |t| * ‖w‖ ≤ |t| * 1 := mul_le_mul_of_nonneg_left hw (abs_nonneg t)
        _ = |t| := mul_one _
        _ < 1 := habs
    have h2 : ‖(t : ℂ) * w‖ = 1 := by
      have htw : (t : ℂ) * w = -1 := eq_neg_of_add_eq_zero_right hzero
      rw [htw, norm_neg, norm_one]
    linarith
  have hφ_maps : ∀ {w : ℂ}, w ∈ ball (0 : ℂ) 1 → φ w ∈ ball (0 : ℂ) 1 := by
    intro w hw
    rw [mem_ball, dist_zero_right] at hw ⊢
    have hden_pos : 0 < ‖1 + (t : ℂ) * w‖ :=
      norm_pos_iff.mpr (hφ_denom hw.le)
    change ‖(w + (t : ℂ)) / (1 + (t : ℂ) * w)‖ < 1
    rw [norm_div, div_lt_one hden_pos]
    have hid : ‖1 + (t : ℂ) * w‖ ^ 2 - ‖w + (t : ℂ)‖ ^ 2 = (1 - t ^ 2) * (1 - ‖w‖ ^ 2) := by
      simp only [complex_norm_sq_eq, Complex.add_re, Complex.add_im, Complex.one_re,
        Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, zero_add]
      ring
    have hpos : 0 < ‖1 + (t : ℂ) * w‖ ^ 2 - ‖w + (t : ℂ)‖ ^ 2 := by
      rw [hid]
      have ht2 : 0 < 1 - t ^ 2 := by nlinarith
      have hw2 : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
      positivity
    nlinarith [norm_nonneg (w + (t : ℂ))]
  have hφ_diff : DifferentiableOn ℂ φ (ball 0 1) := by
    refine (differentiableOn_id.add (differentiableOn_const _)).div
      ((differentiableOn_const _).add (differentiableOn_id.const_mul _)) ?_
    intro w hw
    rw [mem_ball, dist_zero_right] at hw
    exact hφ_denom hw.le
  let Ft : ℂ → ℂ := fun w => bonkAux f (φ w)
  have hsub_b : ball (0 : ℂ) 1 ⊆ ball (0 : ℂ) (6 / 5) := ball_subset_ball (by norm_num)
  have hFt_diff : DifferentiableOn ℂ Ft (ball 0 1) :=
    ((bonkAux_differentiableOn hf).mono hsub_b).comp hφ_diff (fun _ hw => hφ_maps hw)
  have hFt_le : ∀ {w : ℂ}, w ∈ ball (0 : ℂ) 1 → ‖Ft w‖ ≤ 1 :=
    fun hw => bonkAux_norm_le_one hf (ball_subset_closedBall (hφ_maps hw))
  have h1mt : (1 : ℝ) - t ≠ 0 := by linarith
  have h1mtC : (1 : ℂ) - (t : ℂ) ≠ 0 := by
    exact_mod_cast h1mt
  have hφ_neg1 : φ (-1 : ℂ) = -1 := by
    dsimp [φ]
    have hden : (1 : ℂ) + (t : ℂ) * (-1 : ℂ) = 1 - (t : ℂ) := by ring
    rw [hden]
    field_simp [h1mtC]
    ring
  have hφ_d_neg1 : HasDerivAt φ (((1 + t) / (1 - t) : ℝ) : ℂ) (-1 : ℂ) := by
    have hnum : HasDerivAt (fun w : ℂ => w + (t : ℂ)) 1 (-1 : ℂ) :=
      (hasDerivAt_id (-1 : ℂ)).add_const (t : ℂ)
    have hden : HasDerivAt (fun w : ℂ => 1 + (t : ℂ) * w) (t : ℂ) (-1 : ℂ) := by
      simpa using ((hasDerivAt_id (-1 : ℂ)).const_mul (t : ℂ)).const_add 1
    have hden_ne : (1 : ℂ) + (t : ℂ) * (-1 : ℂ) ≠ 0 := by
      have : (1 : ℂ) + (t : ℂ) * (-1 : ℂ) = 1 - (t : ℂ) := by ring
      rwa [this]
    have hq := hnum.div hden hden_ne
    convert hq using 1
    push_cast
    have hd2 : (1 : ℂ) + (t : ℂ) * (-1 : ℂ) = 1 - (t : ℂ) := by ring
    rw [hd2]
    field_simp [h1mtC]
    ring
  have hFt_neg1 : Ft (-1 : ℂ) = 1 := by
    dsimp [Ft]
    rw [hφ_neg1]
    unfold bonkAux bonkSubdisk
    rw [show (1 : ℂ) + (-1 : ℂ) = 0 by ring, mul_zero, hf.map_zero]
    norm_num
  let slopeFt : ℝ := -(1 + t) / (2 * (1 - t))
  have hFt_d_neg1 : HasDerivAt Ft (slopeFt : ℂ) (-1 : ℂ) := by
    have hb : HasDerivAt (bonkAux f) (-1 / 2 : ℂ) (φ (-1 : ℂ)) := by
      rw [hφ_neg1]
      exact bonkAux_hasDerivAt_neg_one hf
    have hc : HasDerivAt (bonkAux f ∘ φ) ((-1 / 2 : ℂ) * (((1 + t) / (1 - t) : ℝ) : ℂ)) (-1 : ℂ) :=
      hb.comp (-1 : ℂ) hφ_d_neg1
    change HasDerivAt (bonkAux f ∘ φ) ((-(1 + t) / (2 * (1 - t)) : ℝ) : ℂ) (-1 : ℂ)
    convert hc using 1
    push_cast
    field_simp [h1mtC]
  set a : ℂ := Ft 0
  have ha_eq : a = bonkAux f (t : ℂ) := by
    dsimp [a, Ft, φ]
    simp
  have ha_lt_one : ‖a‖ < 1 := by
    have ha_le : ‖a‖ ≤ 1 := hFt_le (mem_ball_self zero_lt_one)
    refine lt_of_le_of_ne ha_le ?_
    intro ha_norm1
    have han : AnalyticOnNhd ℂ Ft (ball 0 1) := hFt_diff.analyticOnNhd isOpen_ball
    rcases han.is_constant_or_isOpen (convex_ball (0 : ℂ) 1).isPreconnected with
      ⟨w₀, hconst⟩ | hopen
    · have hw0 : w₀ = a := (hconst 0 (mem_ball_self zero_lt_one)).symm
      have hFt_on_r : ∀ r ∈ Ioo (0 : ℝ) 1, Ft (-(r : ℂ)) = a := by
        intro r hr
        have hmem : -(r : ℂ) ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball, dist_zero_right, norm_neg, Complex.norm_real,
            Real.norm_of_nonneg hr.1.le]
          exact hr.2
        exact (hconst _ hmem).trans hw0
      have htend_neg1 : Tendsto (fun r : ℝ => -(r : ℂ)) (nhdsWithin 1 (Iio 1)) (nhds (-1 : ℂ)) :=
        ((Complex.continuous_ofReal.neg).continuousAt).tendsto.mono_left nhdsWithin_le_nhds
      have hFt_cont : Tendsto (fun r : ℝ => Ft (-(r : ℂ))) (nhdsWithin 1 (Iio 1)) (nhds 1) := by
        rw [← hFt_neg1]
        exact hFt_d_neg1.continuousAt.tendsto.comp htend_neg1
      have hFt_const_lim :
          Tendsto (fun r : ℝ => Ft (-(r : ℂ))) (nhdsWithin 1 (Iio 1)) (nhds a) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
        exact (hFt_on_r r hr).symm
      have ha1 : a = 1 := tendsto_nhds_unique hFt_const_lim hFt_cont
      let γF : ℝ → ℝ := fun x => (Ft (-(x : ℂ))).re
      have hslope_zero :
          ∀ᶠ r in nhdsWithin (1 : ℝ) (Iio 1), slope γF 1 r = 0 := by
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
        dsimp [γF]
        rw [slope_def_field, hFt_on_r r hr, show (-(1 : ℝ) : ℂ) = (-1 : ℂ) by norm_num]
        simp [hFt_neg1, ha1]
      have hlin_neg : HasDerivAt (fun x : ℝ => -(x : ℂ)) (-1 : ℂ) 1 :=
        (Complex.ofRealCLM.hasDerivAt (x := (1 : ℝ))).neg
      have hcompR : HasDerivAt (fun x : ℝ => Ft (-(x : ℂ))) (-(slopeFt : ℂ)) 1 := by
        have h1 : (-((1 : ℝ) : ℂ)) = (-1 : ℂ) := by norm_num
        have hFt' : HasDerivAt Ft (slopeFt : ℂ) (-((1 : ℝ) : ℂ)) := by rwa [h1]
        have hc := (hFt'.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt (1 : ℝ) hlin_neg
        change HasDerivAt (Ft ∘ fun x : ℝ => -(x : ℂ))
          ((ContinuousLinearMap.toSpanSingleton ℂ (slopeFt : ℂ)) (-1)) 1 at hc
        rw [ContinuousLinearMap.toSpanSingleton_apply, neg_one_smul] at hc
        exact hc
      have hreR : HasDerivAt γF (-slopeFt) 1 := by
        have hc := (Complex.reCLM.hasFDerivAt (x := Ft (-((1 : ℝ) : ℂ)))).comp_hasDerivAt
          (1 : ℝ) hcompR
        have heq : Complex.reCLM (-(slopeFt : ℂ)) = -slopeFt := by simp
        rw [heq] at hc
        exact hc
      have htend_s :
          Tendsto (slope γF 1) (nhdsWithin 1 (Iio 1)) (nhds (-slopeFt)) :=
        hreR.tendsto_slope.mono_left (nhdsWithin_mono 1 fun _ hx => ne_of_lt hx)
      have htend_0 :
          Tendsto (slope γF 1) (nhdsWithin 1 (Iio 1)) (nhds 0) :=
        tendsto_const_nhds.congr' (hslope_zero.mono fun _ h => h.symm)
      have hzero_s : -slopeFt = 0 := tendsto_nhds_unique htend_s htend_0
      dsimp [slopeFt] at hzero_s
      have : 1 + t = 0 := by
        have h2ne : 2 * (1 - t) ≠ 0 := by linarith
        have := (div_eq_zero_iff.mp (neg_eq_zero.mp (by linarith : -(-(1 + t) / (2 * (1 - t))) = 0)))
        rcases this with h | h
        · linarith
        · exact absurd h h2ne
      linarith
    · have hisOpen : IsOpen (Ft '' ball 0 1) := hopen (ball 0 1) Subset.rfl isOpen_ball
      have ha_mem : a ∈ Ft '' ball 0 1 := ⟨0, mem_ball_self zero_lt_one, rfl⟩
      rcases Metric.isOpen_iff.mp hisOpen a ha_mem with ⟨ε, hε, hball⟩
      have hpt : a + ((ε / 2 : ℝ) : ℂ) * a ∈ ball a ε := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by linarith), ha_norm1, mul_one]
        linarith
      rcases hball hpt with ⟨w, hw, hw_eq⟩
      have hle := hFt_le hw
      rw [hw_eq] at hle
      have heq : a + ((ε / 2 : ℝ) : ℂ) * a = ((1 + ε / 2 : ℝ) : ℂ) * a := by
        push_cast; ring
      rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), ha_norm1,
        mul_one] at hle
      linarith
  let τ : ℂ → ℂ := fun u => (u - a) / (1 - star a * u)
  have hτ_denom : ∀ {u : ℂ}, ‖u‖ ≤ 1 → 1 - star a * u ≠ 0 := by
    intro u hu hzero
    have h1 : ‖star a * u‖ < 1 := by
      rw [norm_mul, norm_star]
      calc ‖a‖ * ‖u‖ ≤ ‖a‖ * 1 := mul_le_mul_of_nonneg_left hu (norm_nonneg a)
        _ = ‖a‖ := mul_one _
        _ < 1 := ha_lt_one
    have h2 : ‖star a * u‖ = 1 := by
      have hsu : star a * u = 1 := (sub_eq_zero.mp hzero).symm
      rw [hsu, norm_one]
    linarith
  have hτ_le : ∀ {u : ℂ}, ‖u‖ ≤ 1 → ‖τ u‖ ≤ 1 := by
    intro u hu
    have hden_pos : 0 < ‖1 - star a * u‖ := norm_pos_iff.mpr (hτ_denom hu)
    change ‖(u - a) / (1 - star a * u)‖ ≤ 1
    rw [norm_div, div_le_one hden_pos]
    have hid : ‖1 - star a * u‖ ^ 2 - ‖u - a‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖u‖ ^ 2) := by
      simp only [complex_norm_sq_eq, Complex.sub_re, Complex.sub_im, Complex.one_re,
        Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re,
        Complex.conj_im]
      ring
    have hnonneg : 0 ≤ ‖1 - star a * u‖ ^ 2 - ‖u - a‖ ^ 2 := by
      rw [hid]
      have ha2 : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
      have hu2 : 0 ≤ 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
      positivity
    nlinarith [norm_nonneg (u - a)]
  let G : ℂ → ℂ := fun w => τ (Ft w)
  have hG0 : G 0 = 0 := by simp [G, τ, a]
  have hG_diff : DifferentiableOn ℂ G (ball 0 1) := by
    intro w hw
    have hu_le : ‖Ft w‖ ≤ 1 := hFt_le hw
    have hτ_at : DifferentiableAt ℂ τ (Ft w) :=
      (differentiableAt_id.sub (differentiableAt_const a)).div
        ((differentiableAt_const 1).sub ((differentiableAt_const (star a)).mul differentiableAt_id))
        (hτ_denom hu_le)
    exact (hτ_at.comp w (hFt_diff.differentiableAt (isOpen_ball.mem_nhds hw))).differentiableWithinAt
  have hG_maps : MapsTo G (ball 0 1) (closedBall (G 0) 1) := by
    rw [hG0]
    intro w hw
    rw [mem_closedBall_zero_iff]
    exact hτ_le (hFt_le hw)
  have hG_schwarz : ∀ r ∈ Ioo (0 : ℝ) 1, ‖G (-(r : ℂ))‖ ≤ r := by
    intro r hr
    have hmem : -(r : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball, dist_zero_right, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
      exact hr.2
    have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball hG_diff hG_maps hmem
    rw [hG0, dist_zero_right, dist_zero_right, div_one, one_mul, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg hr.1.le] at h
    exact h
  have h1ma_ne : 1 - a ≠ 0 := by
    intro h
    have : a = 1 := (sub_eq_zero.mp h).symm
    rw [this, norm_one] at ha_lt_one
    exact lt_irrefl 1 ha_lt_one
  have h1m_stara_ne : 1 - star a ≠ 0 := by
    have h1 : ‖(1 : ℂ)‖ ≤ 1 := by simp
    simpa using hτ_denom h1
  have hG_neg1 : G (-1 : ℂ) = (1 - a) / (1 - star a) := by
    simp [G, hFt_neg1, τ]
  have hG_neg1_norm : ‖G (-1 : ℂ)‖ = 1 := by
    rw [hG_neg1, norm_div]
    have hst : ‖1 - star a‖ = ‖1 - a‖ := by
      have : 1 - star a = star (1 - a) := by simp
      rw [this, norm_star]
    rw [hst, div_self (norm_ne_zero_iff.mpr h1ma_ne)]
  have hτ_d1 : HasDerivAt τ (((1 - ‖a‖ ^ 2 : ℝ) : ℂ) / (1 - star a) ^ 2) 1 := by
    have hnum : HasDerivAt (fun u : ℂ => u - a) 1 1 := (hasDerivAt_id 1).sub_const a
    have hden : HasDerivAt (fun u : ℂ => 1 - star a * u) (-star a) 1 := by
      simpa using ((hasDerivAt_id (1 : ℂ)).const_mul (star a)).const_sub 1
    have hden1 : 1 - star a * (1 : ℂ) ≠ 0 := by simpa using h1m_stara_ne
    have hq := hnum.div hden hden1
    convert hq using 1
    have hnorm_a : ((‖a‖ ^ 2 : ℝ) : ℂ) = star a * a := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm]
      rfl
    rw [Complex.ofReal_sub, Complex.ofReal_one, hnorm_a]
    congr 1 <;> ring
  let g' : ℂ := (((1 - ‖a‖ ^ 2 : ℝ) : ℂ) / (1 - star a) ^ 2) * (slopeFt : ℂ)
  have hG_d_neg1 : HasDerivAt G g' (-1 : ℂ) := by
    have hτ' : HasDerivAt τ (((1 - ‖a‖ ^ 2 : ℝ) : ℂ) / (1 - star a) ^ 2) (Ft (-1 : ℂ)) := by
      rwa [hFt_neg1]
    exact hτ'.comp (-1 : ℂ) hFt_d_neg1
  let ψ : ℝ → ℝ := fun r => (star (G (-1 : ℂ)) * G (-(r : ℂ))).re
  have hψ1 : ψ 1 = 1 := by
    change (star (G (-1 : ℂ)) * G (-((1 : ℝ) : ℂ))).re = 1
    have h1 : (-((1 : ℝ) : ℂ)) = (-1 : ℂ) := by norm_num
    rw [h1]
    have hmul : star (G (-1 : ℂ)) * G (-1 : ℂ) = ((‖G (-1 : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm]
      rfl
    rw [hmul, hG_neg1_norm]
    norm_num
  have hlin_neg : HasDerivAt (fun r : ℝ => -(r : ℂ)) (-1 : ℂ) 1 :=
    (Complex.ofRealCLM.hasDerivAt (x := (1 : ℝ))).neg
  have hG_compR : HasDerivAt (fun r : ℝ => G (-(r : ℂ))) (-g') 1 := by
    have h1 : (-((1 : ℝ) : ℂ)) = (-1 : ℂ) := by norm_num
    have hG' : HasDerivAt G g' (-((1 : ℝ) : ℂ)) := by rwa [h1]
    have hc := (hG'.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt (1 : ℝ) hlin_neg
    change HasDerivAt (G ∘ fun r : ℝ => -(r : ℂ))
      ((ContinuousLinearMap.toSpanSingleton ℂ g') (-1)) 1 at hc
    rw [ContinuousLinearMap.toSpanSingleton_apply, neg_one_smul] at hc
    exact hc
  have hmul_compR :
      HasDerivAt (fun r : ℝ => star (G (-1 : ℂ)) * G (-(r : ℂ))) (-(star (G (-1 : ℂ)) * g')) 1 := by
    have hc := hG_compR.const_mul (star (G (-1 : ℂ)))
    have heq : star (G (-1 : ℂ)) * (-g') = -(star (G (-1 : ℂ)) * g') := by ring
    rw [heq] at hc
    exact hc
  have hψ_d1 : HasDerivAt ψ (-(star (G (-1 : ℂ)) * g').re) 1 := by
    have hc := (Complex.reCLM.hasFDerivAt
      (x := star (G (-1 : ℂ)) * G (-((1 : ℝ) : ℂ)))).comp_hasDerivAt (1 : ℝ) hmul_compR
    have heq : Complex.reCLM (-(star (G (-1 : ℂ)) * g')) = -(star (G (-1 : ℂ)) * g').re := by
      simp
    rw [heq] at hc
    exact hc
  have hslope_ge : ∀ᶠ r in nhdsWithin (1 : ℝ) (Iio 1), 1 ≤ slope ψ 1 r := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    have hψ_le : ψ r ≤ r := by
      calc ψ r ≤ ‖star (G (-1 : ℂ)) * G (-(r : ℂ))‖ := Complex.re_le_norm _
        _ = ‖G (-1 : ℂ)‖ * ‖G (-(r : ℂ))‖ := by rw [norm_mul, norm_star]
        _ = ‖G (-(r : ℂ))‖ := by rw [hG_neg1_norm, one_mul]
        _ ≤ r := hG_schwarz r hr
    have hr1_neg : r - 1 < 0 := sub_neg.mpr hr.2
    rw [slope_def_field, hψ1]
    rw [le_div_iff_of_neg hr1_neg]
    linarith
  have htend_ψ : Tendsto (slope ψ 1) (nhdsWithin 1 (Iio 1)) (nhds (-(star (G (-1 : ℂ)) * g').re)) :=
    hψ_d1.tendsto_slope.mono_left (nhdsWithin_mono 1 fun _ hx => ne_of_lt hx)
  have hbound : 1 ≤ -(star (G (-1 : ℂ)) * g').re :=
    ge_of_tendsto htend_ψ hslope_ge
  have hprod_eq :
      star (G (-1 : ℂ)) * g' =
        (((1 - ‖a‖ ^ 2) / ‖1 - a‖ ^ 2 * slopeFt : ℝ) : ℂ) := by
    change star (G (-1 : ℂ)) * ((((1 - ‖a‖ ^ 2 : ℝ) : ℂ) / (1 - star a) ^ 2) * (slopeFt : ℂ)) = _
    rw [hG_neg1, star_div₀, star_sub, star_sub, star_one, star_star]
    have hdenom_norm : (1 - a) * (1 - star a) = ((‖1 - a‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.normSq_eq_norm_sq]
      have : (1 - a) * star (1 - a) = (Complex.normSq (1 - a) : ℂ) := Complex.mul_conj (1 - a)
      simpa using this
    have h1ma2_ne : ((‖1 - a‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr h1ma_ne)
    push_cast
    calc (1 - star a) / (1 - a) * (((1 - ‖a‖ ^ 2 : ℂ) / (1 - star a) ^ 2) * (slopeFt : ℂ))
        = (1 - ‖a‖ ^ 2 : ℂ) / ((1 - a) * (1 - star a)) * (slopeFt : ℂ) := by
            field_simp [h1ma_ne, h1m_stara_ne]
      _ = (1 - ‖a‖ ^ 2 : ℂ) / ((‖1 - a‖ ^ 2 : ℝ) : ℂ) * (slopeFt : ℂ) := by rw [hdenom_norm]
      _ = _ := by push_cast; rfl
  rw [hprod_eq, Complex.ofReal_re] at hbound
  dsimp [slopeFt] at hbound
  have h_julia : 2 * (1 - t) / (1 + t) ≤ (1 - ‖a‖ ^ 2) / ‖1 - a‖ ^ 2 := by
    have h1pt_pos : 0 < 1 + t := by linarith
    have h1mt_pos : 0 < 1 - t := by linarith
    have hsimp : -((1 - ‖a‖ ^ 2) / ‖1 - a‖ ^ 2 * (-(1 + t) / (2 * (1 - t)))) =
        ((1 - ‖a‖ ^ 2) / ‖1 - a‖ ^ 2) * ((1 + t) / (2 * (1 - t))) := by ring
    rw [hsimp] at hbound
    rw [div_le_iff₀ h1pt_pos]
    have h2 : 2 * (1 - t) ≤ (1 - ‖a‖ ^ 2) / ‖1 - a‖ ^ 2 * (1 + t) := by
      have := mul_le_mul_of_nonneg_right hbound (by positivity : 0 ≤ 2 * (1 - t))
      calc 2 * (1 - t) = 1 * (2 * (1 - t)) := by ring
        _ ≤ (1 - ‖a‖ ^ 2) / ‖1 - a‖ ^ 2 * ((1 + t) / (2 * (1 - t))) * (2 * (1 - t)) := this
        _ = (1 - ‖a‖ ^ 2) / ‖1 - a‖ ^ 2 * (1 + t) := by field_simp [h1mt_pos.ne']
    exact h2
  have h1ma_pos : 0 < ‖1 - a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h1ma_ne)
  have h1pt_pos : 0 < 1 + t := by linarith
  have hcross : 2 * (1 - t) * ‖1 - a‖ ^ 2 ≤ (1 - ‖a‖ ^ 2) * (1 + t) := by
    have := (div_le_div_iff₀ h1pt_pos h1ma_pos).mp h_julia
    linarith
  rw [complex_norm_sq_eq (1 - a), complex_norm_sq_eq a] at hcross
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, zero_sub] at hcross
  have hare_lt : a.re < 1 := by
    have : a.re ≤ ‖a‖ := Complex.re_le_norm a
    linarith
  have h1mare_pos : 0 < 1 - a.re := by linarith
  have hquad : 2 * (1 - t) * (1 - a.re) ^ 2 ≤ (1 - a.re ^ 2) * (1 + t) := by
    nlinarith [sq_nonneg a.im]
  have hlin_a : 2 * (1 - t) * (1 - a.re) ≤ (1 + a.re) * (1 + t) := by
    have hfac : (1 - a.re ^ 2) * (1 + t) = ((1 + a.re) * (1 + t)) * (1 - a.re) := by ring
    have hfac2 : 2 * (1 - t) * (1 - a.re) ^ 2 = (2 * (1 - t) * (1 - a.re)) * (1 - a.re) := by ring
    rw [hfac, hfac2] at hquad
    exact le_of_mul_le_mul_right hquad h1mare_pos
  have h3mt_pos : 0 < 3 - t := by linarith
  rw [div_le_iff₀ h3mt_pos, ← ha_eq]
  linarith

/-- **Bonk's Sharp Distortion Theorem** (1990): for every normalized Bloch derivative
`f ∈ IsNormalizedBlochDeriv` and every `z` with `‖z‖ < 1 / √3`,
$$\operatorname{Re} f(z) \ge \frac{1 - \sqrt{3}\|z\|}{(1 - \|z\|/\sqrt{3})^3}.$$ -/
theorem bonk_re_lower_bound {f : ℂ → ℂ} (hf : IsNormalizedBlochDeriv f)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) (1 / Real.sqrt 3)) :
    (1 - Real.sqrt 3 * ‖z‖) / (1 - ‖z‖ / Real.sqrt 3) ^ 3 ≤ (f z).re := by
  rw [mem_ball, dist_zero_right] at hz
  by_cases hz0 : z = 0
  · subst hz0
    simp [hf.map_zero]
  · have hr_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hs3_sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    let u : ℂ := ((‖z‖⁻¹ : ℝ) : ℂ) * z
    have hu_norm : ‖u‖ = 1 := by
      change ‖((‖z‖⁻¹ : ℝ) : ℂ) * z‖ = 1
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le),
        inv_mul_cancel₀ hr_pos.ne']
    have hu_mul : u * (‖z‖ : ℂ) = z := by
      dsimp [u]
      have hne : ((‖z‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      calc (((‖z‖⁻¹ : ℝ) : ℂ) * z) * (‖z‖ : ℂ)
          = (((‖z‖⁻¹ : ℝ) : ℂ) * (‖z‖ : ℂ)) * z := by ring
        _ = 1 * z := by
            congr 1
            push_cast
            exact inv_mul_cancel₀ hne
        _ = z := one_mul z
    let t : ℝ := 4 * ‖z‖ / Real.sqrt 3 - 1
    have ht_gt : -1 < t := by
      dsimp [t]
      have : 0 < 4 * ‖z‖ / Real.sqrt 3 := by positivity
      linarith
    have ht_lt_third : t < 1 / 3 := by
      dsimp [t]
      have h1 : ‖z‖ * Real.sqrt 3 < 1 := (lt_div_iff₀ hs3_pos).mp hz
      have h2 : 4 * ‖z‖ < 4 / Real.sqrt 3 := by
        rw [lt_div_iff₀ hs3_pos]
        linarith
      have h3 : (4 / Real.sqrt 3) / Real.sqrt 3 = 4 / 3 := by
        rw [div_div, ← sq, hs3_sq]
      have h4 : 4 * ‖z‖ / Real.sqrt 3 < 4 / 3 := by
        rw [← h3]
        exact div_lt_div_of_pos_right h2 hs3_pos
      linarith
    have ht_lt : t < 1 := by linarith
    have hrot : IsNormalizedBlochDeriv (fun w => f (u * w)) := hf.rotate hu_norm
    have haux := bonkAux_re_ge_on_real hrot ht_gt ht_lt
    have hsub_t : bonkSubdisk (t : ℂ) = (‖z‖ : ℂ) := by
      unfold bonkSubdisk
      dsimp [t]
      push_cast
      have hs3C : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs3_pos.ne'
      field_simp [hs3C]
      ring
    have hfac_t : ((3 - (t : ℂ)) / 4) ^ 2 = (((1 - ‖z‖ / Real.sqrt 3) ^ 2 : ℝ) : ℂ) := by
      have h1 : 3 - t = 4 * (1 - ‖z‖ / Real.sqrt 3) := by dsimp [t]; ring
      have h1C : (3 : ℂ) - (t : ℂ) = 4 * (1 - (‖z‖ : ℂ) / (Real.sqrt 3 : ℂ)) := by
        exact_mod_cast h1
      rw [h1C]
      push_cast
      ring
    have hbonk_eq :
        (bonkAux (fun w => f (u * w)) (t : ℂ)).re =
          (f z).re * (1 - ‖z‖ / Real.sqrt 3) ^ 2 := by
      unfold bonkAux
      rw [hsub_t, hfac_t]
      dsimp only
      rw [hu_mul, mul_comm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, mul_comm]
    rw [hbonk_eq] at haux
    have hden_pos : 0 < 1 - ‖z‖ / Real.sqrt 3 := by
      have : 3 - t = 4 * (1 - ‖z‖ / Real.sqrt 3) := by dsimp [t]; ring
      linarith
    have h3mt : 3 - t = 4 * (1 - ‖z‖ / Real.sqrt 3) := by dsimp [t]; ring
    have h1m3t : 1 - 3 * t = 4 * (1 - Real.sqrt 3 * ‖z‖) := by
      dsimp [t]
      have hsq3 : (3 : ℝ) / Real.sqrt 3 = Real.sqrt 3 := by
        rw [div_eq_iff hs3_pos.ne', ← sq, hs3_sq]
      calc 1 - 3 * (4 * ‖z‖ / Real.sqrt 3 - 1)
          = 4 - 4 * ((3 / Real.sqrt 3) * ‖z‖) := by ring
        _ = 4 * (1 - Real.sqrt 3 * ‖z‖) := by rw [hsq3]; ring
    have hfrac : (1 - 3 * t) / (3 - t) = (1 - Real.sqrt 3 * ‖z‖) / (1 - ‖z‖ / Real.sqrt 3) := by
      rw [h1m3t, h3mt]
      field_simp [hden_pos.ne']
    rw [hfrac] at haux
    have hsq_pos : 0 < (1 - ‖z‖ / Real.sqrt 3) ^ 2 := sq_pos_of_pos hden_pos
    have hdiv := (div_le_iff₀ hsq_pos).mpr haux
    convert hdiv using 1
    field_simp [hden_pos.ne']

/-- Strictly positive real part on the universal Bonk disk `‖z‖ < 1 / √3` for every
`f ∈ IsNormalizedBlochDeriv`. -/
theorem bonk_re_pos {f : ℂ → ℂ} (hf : IsNormalizedBlochDeriv f)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) (1 / Real.sqrt 3)) :
    0 < (f z).re := by
  have hle := bonk_re_lower_bound hf hz
  rw [mem_ball, dist_zero_right] at hz
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hnum_pos : 0 < 1 - Real.sqrt 3 * ‖z‖ := by
    have : Real.sqrt 3 * ‖z‖ < 1 := by
      rw [mul_comm]
      exact (lt_div_iff₀ hs3_pos).mp hz
    linarith
  have hden_pos : 0 < 1 - ‖z‖ / Real.sqrt 3 := by
    have : ‖z‖ < Real.sqrt 3 := by
      have h1 : 1 / Real.sqrt 3 < Real.sqrt 3 := by
        rw [div_lt_iff₀ hs3_pos, ← sq, Real.sq_sqrt (by norm_num)]
        norm_num
      linarith
    have : ‖z‖ / Real.sqrt 3 < 1 := (div_lt_one hs3_pos).mpr this
    linarith
  exact lt_of_lt_of_le (div_pos hnum_pos (pow_pos hden_pos 3)) hle

end TruthMines.Results.BlochAndLandauConstants
