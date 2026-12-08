import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TruthMines.AlmostHadamardAmplification.OrderFour

/-!
# Second-Variation Curvature, Zero-Entry Paths, and Takagi Gap Theorems

This file establishes the analytic core of the Almost-Hadamard amplification theorems:
1. First and second derivatives of entrywise `ℓ^p` energy `E_p` along smooth unitary curves
   `t ↦ W * exp (t • (I • B))` (valid for all `p > 0` at zero-free `W`, and for all `p > 2`
   at arbitrary `W`, including zero entries);
2. Elementary second-derivative local-extremum obstructions on `Matrix.unitaryGroup`;
3. Exact Kronecker factorization `E_p''(0)(U ⊗ H, C ⊗ D) = p * m^(1 - p/2) * ‖D‖_HS^2 * Q_{p, θ}(U, C)`
   whenever `H` is a flat unitary of order `m` and `D` realizes phase `θ`;
4. Two-column real rotations showing that any unitary with a zero entry is never a local maximizer
   of `E_p` for `0 < p < 2`, and admits an explicit smooth unitary path with strictly positive
   one-sided first-order gain in `E_1`;
5. Existence of a Takagi-aligned orthonormal Hermitian basis `{C_γ}` for every unitary `U ∈ U(n)`,
   the strict curvature gap inequalities, and exact + perturbed phase-sum bounds;
6. Universal amplification by the order-four family `hadamard4`: for every nonflat `U ∈ U(n)` there
   exists `z` on the unit circle such that `U ⊗ hadamard4 z` is neither a local maximizer of `E_p`
   (`0 < p < 2`) nor a local minimizer of `E_p` (`p > 2`).
-/

set_option autoImplicit false

open scoped BigOperators Matrix Kronecker Topology

namespace TruthMines.AlmostHadamardAmplification

open TruthMines.Core

/-! ## Entrywise second-variation curvature along unitary exponential curves -/

section SecondVariation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Unnormalized second-variation quadratic form for `E_p` at `W` in Hermitian direction `B`
(equal to `E_p''(0) / p`). -/
noncomputable def entryEnergyCurvature (p : ℝ) (W B : Matrix ι ι ℂ) : ℝ :=
  (∑ i, ∑ j, ‖W i j‖ ^ (p - 2) *
      (‖(W * B) i j‖ ^ 2 + (p - 2) * ((W * B) i j * star (entryPhase W i j)).im ^ 2)) -
    ∑ i, ∑ j, ‖W i j‖ ^ (p - 2) * (star (W i j) * (W * (B * B)) i j).re

/-- First-variation directional derivative of `E_p / p` at `W` in Hermitian direction `B`. -/
noncomputable def entryEnergyFirstDeriv (p : ℝ) (W B : Matrix ι ι ℂ) : ℝ :=
  ∑ i, ∑ j, ‖W i j‖ ^ (p - 2) * (star (W i j) * (Complex.I • (W * B)) i j).re

private lemma mul_rpow_of_pos_right {x y r : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    (x * y) ^ r = x ^ r * y ^ r := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · by_cases hr : r = 0
    · subst hr; simp
    · simp [Real.zero_rpow hr]
  · exact Real.mul_rpow (le_of_lt hxpos) (le_of_lt hy)

private lemma norm_sq_eq_re_sq_add_im_sq (z : ℂ) :
    ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

private lemma star_mul_re_eq (z w : ℂ) :
    (star z * w).re = z.re * w.re + z.im * w.im := by
  simp [Complex.mul_re]

private lemma hasDerivAt_re_comp {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => (f s).re) f'.re t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf

private lemma hasDerivAt_im_comp {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => (f s).im) f'.im t :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf

private lemma hasDerivAt_norm_sq_curve {f : ℝ → ℂ} {v' : ℂ} {t : ℝ} (hf : HasDerivAt f v' t) :
    HasDerivAt (fun s => ‖f s‖ ^ 2) (2 * (star (f t) * v').re) t := by
  have hfun : (fun s => ‖f s‖ ^ 2) = fun s => (f s).re ^ 2 + (f s).im ^ 2 := by
    funext s; exact norm_sq_eq_re_sq_add_im_sq (f s)
  rw [hfun]
  have hre : HasDerivAt (fun s => (f s).re ^ 2) (2 * (f t).re * v'.re) t := by
    convert (hasDerivAt_re_comp hf).mul (hasDerivAt_re_comp hf) using 1
    · funext s; simp only [Pi.mul_apply, sq]
    · ring
  have him : HasDerivAt (fun s => (f s).im ^ 2) (2 * (f t).im * v'.im) t := by
    convert (hasDerivAt_im_comp hf).mul (hasDerivAt_im_comp hf) using 1
    · funext s; simp only [Pi.mul_apply, sq]
    · ring
  convert hre.add him using 1
  rw [star_mul_re_eq]
  ring

private lemma hasDerivAt_norm_sq_deriv_curve {f f' : ℝ → ℂ} {v'' : ℂ} {t : ℝ}
    (hf : HasDerivAt f (f' t) t) (hf' : HasDerivAt f' v'' t) :
    HasDerivAt (fun s => 2 * (star (f s) * f' s).re)
      (2 * (‖f' t‖ ^ 2 + (star (f t) * v'').re)) t := by
  have hfun : (fun s => 2 * (star (f s) * f' s).re) =
      fun s => 2 * ((f s).re * (f' s).re + (f s).im * (f' s).im) := by
    funext s; rw [star_mul_re_eq]
  rw [hfun]
  have h1 := (hasDerivAt_re_comp hf).mul (hasDerivAt_re_comp hf')
  have h2 := (hasDerivAt_im_comp hf).mul (hasDerivAt_im_comp hf')
  have h3 := (h1.add h2).const_mul (2 : ℝ)
  convert h3 using 1
  rw [norm_sq_eq_re_sq_add_im_sq, star_mul_re_eq]
  ring

private lemma hasDerivAt_entry_rpow_nonzero (p : ℝ) (W B : Matrix ι ι ℂ) (i j : ι)
    (hW : W i j ≠ 0) :
    let w : ℝ → ℂ := fun s => unitaryExpCurve W B s i j
    let w' : ℝ → ℂ := fun s => (unitaryExpCurve W B s * (Complex.I • B)) i j
    let g : ℝ → ℝ := fun s => p * (‖w s‖ ^ 2) ^ (p / 2 - 1) * (star (w s) * w' s).re
    (∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun s => ‖w s‖ ^ p) (g t) t) ∧
    HasDerivAt g
      (p * (‖W i j‖ ^ (p - 2) *
          (‖(W * B) i j‖ ^ 2 + (p - 2) * ((W * B) i j * star (entryPhase W i j)).im ^ 2) -
        ‖W i j‖ ^ (p - 2) * (star (W i j) * (W * (B * B)) i j).re)) 0 := by
  intro w w' g
  have hw : ∀ t, HasDerivAt w (w' t) t := fun t => hasDerivAt_unitaryExpCurve_entry W B i j t
  have hw' : ∀ t, HasDerivAt w' (-((unitaryExpCurve W B t * (B * B)) i j)) t :=
    fun t => hasDerivAt_unitaryExpCurve_deriv_entry W B i j t
  have hw0 : w 0 = W i j := by simp [w, unitaryExpCurve_zero]
  have hw'0 : w' 0 = Complex.I * (W * B) i j := by
    simp [w', unitaryExpCurve_zero, Matrix.smul_apply, smul_eq_mul]
  have hq : ∀ t, HasDerivAt (fun s => ‖w s‖ ^ 2) (2 * (star (w t) * w' t).re) t :=
    fun t => hasDerivAt_norm_sq_curve (hw t)
  have hq' : ∀ t, HasDerivAt (fun s => 2 * (star (w s) * w' s).re)
      (2 * (‖w' t‖ ^ 2 + (star (w t) * (-((unitaryExpCurve W B t * (B * B)) i j))).re)) t :=
    fun t => hasDerivAt_norm_sq_deriv_curve (hw t) (hw' t)
  have hq0_pos : 0 < ‖w 0‖ ^ 2 := by
    rw [hw0]; exact sq_pos_of_pos (norm_pos_iff.mpr hW)
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < ‖w t‖ ^ 2 :=
    (hq 0).continuousAt.eventually (lt_mem_nhds hq0_pos)
  constructor
  · filter_upwards [hev] with t ht
    have hfun : (fun s => ‖w s‖ ^ p) = fun s => (‖w s‖ ^ 2) ^ (p / 2) := by
      funext s
      rw [← Real.rpow_two ‖w s‖, ← Real.rpow_mul (norm_nonneg _)]
      congr 1; ring
    rw [hfun]
    have hcomp : HasDerivAt (fun s => (‖w s‖ ^ 2) ^ (p / 2))
        ((p / 2) * (‖w t‖ ^ 2) ^ (p / 2 - 1) * (2 * (star (w t) * w' t).re)) t := by
      simpa only [Function.comp_def] using
        (Real.hasDerivAt_rpow_const (p := p / 2) (Or.inl (ne_of_gt ht))).comp t (hq t)
    convert hcomp using 1
    dsimp only [g]
    ring
  · have hq0_ne : ‖w 0‖ ^ 2 ≠ 0 := ne_of_gt hq0_pos
    have hrpow : HasDerivAt (fun s => (‖w s‖ ^ 2) ^ (p / 2 - 1))
        ((p / 2 - 1) * (‖w 0‖ ^ 2) ^ (p / 2 - 1 - 1) * (2 * (star (w 0) * w' 0).re)) 0 := by
      simpa only [Function.comp_def] using
        (Real.hasDerivAt_rpow_const (p := p / 2 - 1) (Or.inl hq0_ne)).comp 0 (hq 0)
    have hmul : HasDerivAt (fun s => (p / 2) * ((‖w s‖ ^ 2) ^ (p / 2 - 1) *
          (2 * (star (w s) * w' s).re)))
        ((p / 2) * (((p / 2 - 1) * (‖w 0‖ ^ 2) ^ (p / 2 - 1 - 1) * (2 * (star (w 0) * w' 0).re)) *
            (2 * (star (w 0) * w' 0).re) +
          (‖w 0‖ ^ 2) ^ (p / 2 - 1) *
            (2 * (‖w' 0‖ ^ 2 + (star (w 0) * (-((unitaryExpCurve W B 0 * (B * B)) i j))).re)))) 0 :=
      (hrpow.mul (hq' 0)).const_mul (p / 2)
    have hgeq : g = fun s => (p / 2) * ((‖w s‖ ^ 2) ^ (p / 2 - 1) * (2 * (star (w s) * w' s).re)) := by
      funext s; dsimp [g]; ring
    rw [hgeq]
    convert hmul using 1
    have hnorm_pos : 0 < ‖W i j‖ := norm_pos_iff.mpr hW
    have hp1 : (‖w 0‖ ^ 2) ^ (p / 2 - 1) = ‖W i j‖ ^ (p - 2) := by
      rw [hw0, ← Real.rpow_two ‖W i j‖, ← Real.rpow_mul (norm_nonneg _)]
      congr 1; ring
    have hp2 : (‖w 0‖ ^ 2) ^ (p / 2 - 1 - 1) = ‖W i j‖ ^ (p - 4) := by
      rw [hw0, ← Real.rpow_two ‖W i j‖, ← Real.rpow_mul (norm_nonneg _)]
      congr 1; ring
    have hw'norm : ‖w' 0‖ ^ 2 = ‖(W * B) i j‖ ^ 2 := by
      rw [hw'0, norm_mul, Complex.norm_I, one_mul]
    have hre0 : (star (W i j) * w' 0).re ^ 2 =
        ‖W i j‖ ^ 2 * ((W * B) i j * star (entryPhase W i j)).im ^ 2 := by
      rw [hw'0]
      have hstar : star (W i j) = (‖W i j‖ : ℂ) * star (entryPhase W i j) := by
        have := congrArg star (norm_mul_entryPhase W i j)
        simp only [star_mul', Complex.star_def, Complex.conj_ofReal] at this
        rw [← Complex.star_def] at this
        exact this.symm
      rw [hstar]
      have hcalc : ((‖W i j‖ : ℂ) * star (entryPhase W i j) * (Complex.I * (W * B) i j)).re =
          -‖W i j‖ * ((W * B) i j * star (entryPhase W i j)).im := by
        have heq : (‖W i j‖ : ℂ) * star (entryPhase W i j) * (Complex.I * (W * B) i j) =
            (‖W i j‖ : ℂ) * (Complex.I * ((W * B) i j * star (entryPhase W i j))) := by ring
        rw [heq, Complex.re_ofReal_mul, Complex.I_mul_re]
        ring
      rw [hcalc]
      ring
    have hrpow_comb : ‖W i j‖ ^ (p - 4) * ‖W i j‖ ^ 2 = ‖W i j‖ ^ (p - 2) := by
      rw [← Real.rpow_two ‖W i j‖, ← Real.rpow_add hnorm_pos]
      congr 1; ring
    rw [hp1, hp2, hw'norm, hw0, unitaryExpCurve_zero, mul_neg, Complex.neg_re]
    calc p * (‖W i j‖ ^ (p - 2) *
              (‖(W * B) i j‖ ^ 2 + (p - 2) * ((W * B) i j * star (entryPhase W i j)).im ^ 2) -
            ‖W i j‖ ^ (p - 2) * (star (W i j) * (W * (B * B)) i j).re)
        = p * ((p - 2) * (‖W i j‖ ^ (p - 4) * ‖W i j‖ ^ 2) *
              ((W * B) i j * star (entryPhase W i j)).im ^ 2 +
            ‖W i j‖ ^ (p - 2) * (‖(W * B) i j‖ ^ 2 + -(star (W i j) * (W * (B * B)) i j).re)) := by
          rw [hrpow_comb]; ring
      _ = p * ((p - 2) * ‖W i j‖ ^ (p - 4) * (star (W i j) * w' 0).re ^ 2 +
            ‖W i j‖ ^ (p - 2) * (‖(W * B) i j‖ ^ 2 + -(star (W i j) * (W * (B * B)) i j).re)) := by
          rw [hre0]; ring
      _ = p / 2 * ((p / 2 - 1) * ‖W i j‖ ^ (p - 4) * (2 * (star (W i j) * w' 0).re) *
              (2 * (star (W i j) * w' 0).re) +
            ‖W i j‖ ^ (p - 2) *
              (2 * (‖(W * B) i j‖ ^ 2 + -(star (W i j) * (W * (B * B)) i j).re))) := by
          ring

private lemma hasDerivAt_entry_rpow_zero_of_two_lt {p : ℝ} (hp2 : 2 < p)
    (W B : Matrix ι ι ℂ) (i j : ι) (hW0 : W i j = 0) :
    let w : ℝ → ℂ := fun s => unitaryExpCurve W B s i j
    let w' : ℝ → ℂ := fun s => (unitaryExpCurve W B s * (Complex.I • B)) i j
    let g : ℝ → ℝ := fun s => p * (‖w s‖ ^ 2) ^ (p / 2 - 1) * (star (w s) * w' s).re
    (∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun s => ‖w s‖ ^ p) (g t) t) ∧
    HasDerivAt g
      (p * (‖W i j‖ ^ (p - 2) *
          (‖(W * B) i j‖ ^ 2 + (p - 2) * ((W * B) i j * star (entryPhase W i j)).im ^ 2) -
        ‖W i j‖ ^ (p - 2) * (star (W i j) * (W * (B * B)) i j).re)) 0 := by
  intro w w' g
  have hw : ∀ t, HasDerivAt w (w' t) t := fun t => hasDerivAt_unitaryExpCurve_entry W B i j t
  have hw' : ∀ t, HasDerivAt w' (-((unitaryExpCurve W B t * (B * B)) i j)) t :=
    fun t => hasDerivAt_unitaryExpCurve_deriv_entry W B i j t
  have hw0 : w 0 = 0 := by simp [w, unitaryExpCurve_zero, hW0]
  have hq : ∀ t, HasDerivAt (fun s => ‖w s‖ ^ 2) (2 * (star (w t) * w' t).re) t :=
    fun t => hasDerivAt_norm_sq_curve (hw t)
  have hq' : HasDerivAt (fun s => 2 * (star (w s) * w' s).re)
      (2 * (‖w' 0‖ ^ 2 + (star (w 0) * (-((unitaryExpCurve W B 0 * (B * B)) i j))).re)) 0 :=
    hasDerivAt_norm_sq_deriv_curve (hw 0) (hw' 0)
  have htarget0 :
      p * (‖W i j‖ ^ (p - 2) *
          (‖(W * B) i j‖ ^ 2 + (p - 2) * ((W * B) i j * star (entryPhase W i j)).im ^ 2) -
        ‖W i j‖ ^ (p - 2) * (star (W i j) * (W * (B * B)) i j).re) = 0 := by
    rw [hW0, norm_zero, Real.zero_rpow (by linarith : p - 2 ≠ 0)]
    ring
  rw [htarget0]
  constructor
  · refine Filter.Eventually.of_forall fun t => ?_
    have hfun : (fun s => ‖w s‖ ^ p) = fun s => (‖w s‖ ^ 2) ^ (p / 2) := by
      funext s
      rw [← Real.rpow_two ‖w s‖, ← Real.rpow_mul (norm_nonneg _)]
      congr 1; ring
    rw [hfun]
    have hcomp : HasDerivAt (fun s => (‖w s‖ ^ 2) ^ (p / 2))
        ((p / 2) * (‖w t‖ ^ 2) ^ (p / 2 - 1) * (2 * (star (w t) * w' t).re)) t := by
      simpa only [Function.comp_def] using
        (Real.hasDerivAt_rpow_const (p := p / 2)
          (Or.inr (by linarith : (1 : ℝ) ≤ p / 2))).comp t (hq t)
    convert hcomp using 1
    dsimp only [g]
    ring
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have hslope_q' : Filter.Tendsto (fun t : ℝ => t⁻¹ * (2 * (star (w t) * w' t).re))
        (𝓝[≠] (0 : ℝ))
        (𝓝 (2 * (‖w' 0‖ ^ 2 + (star (w 0) * (-((unitaryExpCurve W B 0 * (B * B)) i j))).re))) := by
      have h := hasDerivAt_iff_tendsto_slope_zero.mp hq'
      simpa [hw0, smul_eq_mul] using h
    have hpow_lim : Filter.Tendsto (fun t : ℝ => (‖w t‖ ^ 2) ^ (p / 2 - 1))
        (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have hcont : ContinuousAt (fun s => (‖w s‖ ^ 2) ^ (p / 2 - 1)) 0 :=
        ((hq 0).continuousAt).rpow_const (Or.inr (by linarith : (0 : ℝ) ≤ p / 2 - 1))
      have h0 : (‖w 0‖ ^ 2) ^ (p / 2 - 1) = 0 := by
        rw [hw0, norm_zero, zero_pow (by norm_num), Real.zero_rpow (by linarith : p / 2 - 1 ≠ 0)]
      have ht := hcont.tendsto
      rw [h0] at ht
      exact ht.mono_left nhdsWithin_le_nhds
    have hprod := (hpow_lim.const_mul (p / 2)).mul hslope_q'
    simp only [mul_zero, zero_mul] at hprod
    refine hprod.congr' (Filter.Eventually.of_forall fun t => ?_)
    simp only [g, hw0, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
      Real.zero_rpow (by linarith : p / 2 - 1 ≠ 0), zero_add, mul_zero, zero_mul, sub_zero,
      smul_eq_mul]
    ring

/-- First and second derivative of `t ↦ entryEnergy p (unitaryExpCurve W B t)` at `t = 0`,
valid whenever `W` is zero-free or `p > 2`. -/
theorem hasDerivAt_entryEnergy_secondDeriv (p : ℝ) (W B : Matrix ι ι ℂ)
    (hvalid : (∀ i j, W i j ≠ 0) ∨ 2 < p) :
    ∃ g : ℝ → ℝ,
      (∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun s => entryEnergy p (unitaryExpCurve W B s)) (g t) t) ∧
      g 0 = p * entryEnergyFirstDeriv p W B ∧
      HasDerivAt g (p * entryEnergyCurvature p W B) 0 := by
  let gEntry : ι → ι → ℝ → ℝ := fun i j s =>
    p * (‖unitaryExpCurve W B s i j‖ ^ 2) ^ (p / 2 - 1) *
      (star (unitaryExpCurve W B s i j) * (unitaryExpCurve W B s * (Complex.I • B)) i j).re
  let g : ℝ → ℝ := fun s => ∑ i, ∑ j, gEntry i j s
  have hentry : ∀ i j,
      (∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun s => ‖unitaryExpCurve W B s i j‖ ^ p) (gEntry i j t) t) ∧
      HasDerivAt (gEntry i j)
        (p * (‖W i j‖ ^ (p - 2) *
            (‖(W * B) i j‖ ^ 2 + (p - 2) * ((W * B) i j * star (entryPhase W i j)).im ^ 2) -
          ‖W i j‖ ^ (p - 2) * (star (W i j) * (W * (B * B)) i j).re)) 0 := by
    intro i j
    by_cases hWij : W i j = 0
    · rcases hvalid with hnz | hp2
      · exact (hnz i j hWij).elim
      · exact hasDerivAt_entry_rpow_zero_of_two_lt hp2 W B i j hWij
    · exact hasDerivAt_entry_rpow_nonzero p W B i j hWij
  refine ⟨g, ?_, ?_, ?_⟩
  · have hall : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i : ι, ∀ j : ι,
        HasDerivAt (fun s => ‖unitaryExpCurve W B s i j‖ ^ p) (gEntry i j t) t := by
      rw [Filter.eventually_all]
      intro i
      rw [Filter.eventually_all]
      intro j
      exact (hentry i j).1
    filter_upwards [hall] with t ht
    change HasDerivAt (fun s => ∑ i, ∑ j, ‖unitaryExpCurve W B s i j‖ ^ p)
      (∑ i, ∑ j, gEntry i j t) t
    exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ht i j
  · simp only [g, gEntry, entryEnergyFirstDeriv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [unitaryExpCurve_zero, Matrix.mul_smul]
    have hpow : (‖W i j‖ ^ 2) ^ (p / 2 - 1) = ‖W i j‖ ^ (p - 2) := by
      rw [← Real.rpow_two ‖W i j‖, ← Real.rpow_mul (norm_nonneg _)]
      congr 1; ring
    rw [hpow, mul_assoc]
  · have hsum := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
      HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) => (hentry i j).2
    convert hsum using 1
    unfold entryEnergyCurvature
    simp only [Finset.sum_sub_distrib, Finset.mul_sum, mul_sub]

/-- Elementary second-derivative obstruction: a real function with strictly positive second
derivative at `0` cannot have a local maximum at `0`. -/
theorem not_isLocalMax_of_secondDeriv_pos {f g : ℝ → ℝ} {d2 : ℝ}
    (hfg : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt f (g t) t)
    (hg : HasDerivAt g d2 0) (hd2 : 0 < d2) :
    ¬ IsLocalMax f 0 := by
  intro hmax
  have hf0 : HasDerivAt f (g 0) 0 := hfg.self_of_nhds
  have hg0 : g 0 = 0 := hmax.hasDerivAt_eq_zero hf0
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hg
  have hpos_slope : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < t⁻¹ * g t := by
    have hlt := hslope.eventually (lt_mem_nhds hd2)
    filter_upwards [hlt] with t ht
    simpa [hg0, smul_eq_mul] using ht
  rw [eventually_nhdsWithin_iff] at hpos_slope
  have hall : ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt f (g t) t ∧ f t ≤ f 0 ∧ (t ≠ 0 → 0 < t⁻¹ * g t) :=
    hfg.and (hmax.and hpos_slope)
  rcases Metric.eventually_nhds_iff.mp hall with ⟨ε, hε, hball⟩
  have hδ : 0 < ε / 2 := half_pos hε
  have hcont : ContinuousOn f (Set.Icc 0 (ε / 2)) := fun x hx => by
    have hdist : dist x 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1]; linarith [hx.2]
    exact (hball hdist).1.continuousAt.continuousWithinAt
  have hderiv : ∀ x ∈ Set.Ioo 0 (ε / 2), HasDerivAt f (g x) x := fun x hx => by
    have hdist : dist x 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]; linarith [hx.2]
    exact (hball hdist).1
  rcases exists_hasDerivAt_eq_slope f g hδ hcont hderiv with ⟨c, hc, hslope_eq⟩
  have hc_dist : dist c 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]; linarith [hc.2]
  have hgc_pos : 0 < g c := by
    have hinv := (hball hc_dist).2.2 (ne_of_gt hc.1)
    have hmul := mul_pos hc.1 hinv
    rwa [mul_inv_cancel_left₀ (ne_of_gt hc.1)] at hmul
  have hle : f (ε / 2) ≤ f 0 := by
    have hdist : dist (ε / 2) 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ]; linarith
    exact (hball hdist).2.1
  have hgc_le : g c ≤ 0 := by
    rw [hslope_eq]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (le_of_lt (sub_pos.mpr hδ))
  linarith

/-- Elementary second-derivative obstruction: a real function with strictly negative second
derivative at `0` cannot have a local minimum at `0`. -/
theorem not_isLocalMin_of_secondDeriv_neg {f g : ℝ → ℝ} {d2 : ℝ}
    (hfg : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt f (g t) t)
    (hg : HasDerivAt g d2 0) (hd2 : d2 < 0) :
    ¬ IsLocalMin f 0 := by
  intro hmin
  have hmax : IsLocalMax (fun t => -f t) 0 := hmin.neg
  have hfg' : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun s => -f s) (-g t) t :=
    hfg.mono fun t ht => ht.neg
  exact not_isLocalMax_of_secondDeriv_pos hfg' hg.neg (neg_pos.mpr hd2) hmax

/-- Positive curvature along a Hermitian direction rules out a local maximum on `U(ι)`. -/
theorem not_isLocalMaxOnUnitary_of_curvature_pos {p : ℝ} (hp : 0 < p)
    {W B : Matrix ι ι ℂ} (hB : B.IsHermitian)
    (hvalid : (∀ i j, W i j ≠ 0) ∨ 2 < p)
    (hcurv : 0 < entryEnergyCurvature p W B) :
    ¬ IsLocalMaxOnUnitary p W := by
  rintro ⟨hW, hmax⟩
  have hcomp : IsLocalMax (fun t : ℝ => entryEnergy p (unitaryExpCurve W B t)) 0 := by
    have htend : Filter.Tendsto (unitaryExpCurve W B) (𝓝 (0 : ℝ))
        (𝓝[Matrix.unitaryGroup ι ℂ] W) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Filter.Eventually.of_forall fun t => unitaryExpCurve_mem_unitaryGroup hW hB t)
      have ht := (continuous_unitaryExpCurve W B).continuousAt (x := (0 : ℝ)).tendsto
      rwa [unitaryExpCurve_zero] at ht
    have hev := htend.eventually hmax
    filter_upwards [hev] with t ht
    simpa only [unitaryExpCurve_zero] using ht
  rcases hasDerivAt_entryEnergy_secondDeriv p W B hvalid with ⟨g, hfg, _, hg⟩
  exact not_isLocalMax_of_secondDeriv_pos hfg hg (mul_pos hp hcurv) hcomp

/-- Negative curvature along a Hermitian direction rules out a local minimum on `U(ι)`. -/
theorem not_isLocalMinOnUnitary_of_curvature_neg {p : ℝ} (hp : 0 < p)
    {W B : Matrix ι ι ℂ} (hB : B.IsHermitian)
    (hvalid : (∀ i j, W i j ≠ 0) ∨ 2 < p)
    (hcurv : entryEnergyCurvature p W B < 0) :
    ¬ IsLocalMinOnUnitary p W := by
  rintro ⟨hW, hmin⟩
  have hcomp : IsLocalMin (fun t : ℝ => entryEnergy p (unitaryExpCurve W B t)) 0 := by
    have htend : Filter.Tendsto (unitaryExpCurve W B) (𝓝 (0 : ℝ))
        (𝓝[Matrix.unitaryGroup ι ℂ] W) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Filter.Eventually.of_forall fun t => unitaryExpCurve_mem_unitaryGroup hW hB t)
      have ht := (continuous_unitaryExpCurve W B).continuousAt (x := (0 : ℝ)).tendsto
      rwa [unitaryExpCurve_zero] at ht
    have hev := htend.eventually hmin
    filter_upwards [hev] with t ht
    simpa only [unitaryExpCurve_zero] using ht
  rcases hasDerivAt_entryEnergy_secondDeriv p W B hvalid with ⟨g, hfg, _, hg⟩
  exact not_isLocalMin_of_secondDeriv_neg hfg hg (mul_neg_of_pos_of_neg hp hcurv) hcomp

end SecondVariation

/-! ## Exact Kronecker product curvature factorization -/

section KroneckerFactorization

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq ι] in
/-- Exact Kronecker curvature factorization: when `H` is a flat unitary of order `m = |κ|` and
`D` is Hermitian realizing phase `θ`, the curvature of `E_p` at `U ⊗ H` in direction `C ⊗ D`
factors as `m^(1 - p/2) * ‖D‖_HS^2 * Q_{p, θ}(U, C)`. -/
theorem entryEnergyCurvature_kronecker_of_phase (p θ : ℝ)
    {U C : Matrix ι ι ℂ} {H D : Matrix κ κ ℂ}
    (hH : H ∈ Matrix.unitaryGroup κ ℂ) (hflat : IsFlat H) (hDherm : D.IsHermitian)
    (hphase : ∀ k l,
      ((H * D) k l * star (entryPhase H k l) * Complex.exp (-(Complex.I * (θ : ℂ)))).im = 0) :
    entryEnergyCurvature p (U ⊗ₖ H) (C ⊗ₖ D) =
      (Fintype.card κ : ℝ) ^ (1 - p / 2) * hsNormSq D * normalizedCurvature p θ U C := by
  by_cases hm : Fintype.card κ = 0
  · have : IsEmpty κ := Fintype.card_eq_zero_iff.mp hm
    simp [entryEnergyCurvature, hsNormSq]
  have hm_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  have hsqrt_pos : 0 < (Real.sqrt (Fintype.card κ))⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos.mpr hm_pos)
  have hscale : ((Real.sqrt (Fintype.card κ))⁻¹) ^ (p - 2) =
      (Fintype.card κ : ℝ) ^ (1 - p / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (le_of_lt hm_pos), ← Real.rpow_mul (le_of_lt hm_pos)]
    congr 1; ring
  have hnorm_pow : ∀ a b k l,
      ‖(U ⊗ₖ H) (a, k) (b, l)‖ ^ (p - 2) =
        (Fintype.card κ : ℝ) ^ (1 - p / 2) * ‖U a b‖ ^ (p - 2) := by
    intro a b k l
    rw [Matrix.kronecker_apply, norm_mul, hflat k l,
      mul_rpow_of_pos_right (norm_nonneg _) hsqrt_pos, hscale, mul_comm]
  have hHD_hs : ∑ k : κ, ∑ l : κ, ‖(H * D) k l‖ ^ 2 = hsNormSq D := hsNormSq_mul_left_unitary hH D
  have hHD_phase : ∀ k l,
      ∃ r : ℝ, (H * D) k l * star (entryPhase H k l) =
          (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ∧
        r ^ 2 = ‖(H * D) k l‖ ^ 2 := by
    intro k l
    let z := (H * D) k l * star (entryPhase H k l) * Complex.exp (-(Complex.I * (θ : ℂ)))
    refine ⟨z.re, ?_, ?_⟩
    · have hz_im : z.im = 0 := hphase k l
      have hz_eq : z = (z.re : ℂ) := Complex.ext rfl (by simpa using hz_im)
      have hexp : Complex.exp (-(Complex.I * (θ : ℂ))) * Complex.exp (Complex.I * (θ : ℂ)) = 1 := by
        rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
      calc (H * D) k l * star (entryPhase H k l)
          = z * Complex.exp (Complex.I * (θ : ℂ)) := by
            simp only [z]; rw [mul_assoc, hexp, mul_one]
        _ = (z.re : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) :=
            congrArg (· * Complex.exp (Complex.I * (θ : ℂ))) hz_eq
    · have hnorm_z : ‖z‖ = ‖(H * D) k l‖ := by
        have hexp : ‖Complex.exp (-(Complex.I * (θ : ℂ)))‖ = 1 := by
          have : -(Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [this]; exact Complex.norm_exp_ofReal_mul_I (-θ)
        simp only [z, norm_mul, norm_star, norm_entryPhase_of_ne_zero (hflat.ne_zero k l), hexp,
          mul_one]
      have hsq := norm_sq_eq_re_sq_add_im_sq z
      rw [hnorm_z, hphase k l] at hsq
      linarith
  have hacc_H : ∑ k : κ, ∑ l : κ, star (H k l) * (H * (D * D)) k l = (hsNormSq D : ℂ) := by
    calc ∑ k : κ, ∑ l : κ, star (H k l) * (H * (D * D)) k l
        = hsInner H (H * (D * D)) := (hsInner_eq_sum _ _).symm
      _ = hsInner (H * 1) (H * (D * D)) := by rw [mul_one]
      _ = hsInner 1 (D * D) := hsInner_mul_left_unitary hH 1 (D * D)
      _ = hsInner D D := by
          unfold hsInner
          rw [Matrix.conjTranspose_one, one_mul, hDherm.eq]
      _ = (hsNormSq D : ℂ) := hsInner_self_eq_hsNormSq D
  unfold entryEnergyCurvature normalizedCurvature
  rw [mul_sub]
  congr 1
  · simp only [Fintype.sum_prod_type]
    calc ∑ a : ι, ∑ k : κ, ∑ b : ι, ∑ l : κ,
            ‖(U ⊗ₖ H) (a, k) (b, l)‖ ^ (p - 2) *
              (‖((U ⊗ₖ H) * (C ⊗ₖ D)) (a, k) (b, l)‖ ^ 2 +
                (p - 2) * (((U ⊗ₖ H) * (C ⊗ₖ D)) (a, k) (b, l) *
                  star (entryPhase (U ⊗ₖ H) (a, k) (b, l))).im ^ 2)
        = ∑ a : ι, ∑ b : ι, ∑ k : κ, ∑ l : κ,
            (Fintype.card κ : ℝ) ^ (1 - p / 2) * ‖U a b‖ ^ (p - 2) *
              (‖(H * D) k l‖ ^ 2 *
                (‖(U * C) a b‖ ^ 2 +
                  (p - 2) * (Complex.exp (Complex.I * (θ : ℂ)) * (U * C) a b *
                    star (entryPhase U a b)).im ^ 2)) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ =>
            Finset.sum_congr rfl fun l _ => ?_
          rw [hnorm_pow a b k l, kronecker_mul_kronecker, Matrix.kronecker_apply, norm_mul,
            mul_pow, entryPhase_kronecker, star_mul']
          rcases hHD_phase k l with ⟨r, hr_eq, hr_sq⟩
          have him_eq :
              (((U * C) a b * (H * D) k l) *
                  (star (entryPhase U a b) * star (entryPhase H k l))).im ^ 2 =
                ‖(H * D) k l‖ ^ 2 *
                  (Complex.exp (Complex.I * (θ : ℂ)) * (U * C) a b *
                    star (entryPhase U a b)).im ^ 2 := by
            have hprod :
                (U * C) a b * (H * D) k l *
                    (star (entryPhase U a b) * star (entryPhase H k l)) =
                  (r : ℂ) * (Complex.exp (Complex.I * (θ : ℂ)) * (U * C) a b *
                    star (entryPhase U a b)) := by
              calc (U * C) a b * (H * D) k l *
                      (star (entryPhase U a b) * star (entryPhase H k l))
                  = ((H * D) k l * star (entryPhase H k l)) *
                      ((U * C) a b * star (entryPhase U a b)) := by ring
                _ = ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
                      ((U * C) a b * star (entryPhase U a b)) := by rw [hr_eq]
                _ = (r : ℂ) * (Complex.exp (Complex.I * (θ : ℂ)) * (U * C) a b *
                      star (entryPhase U a b)) := by ring
            rw [hprod, Complex.im_ofReal_mul, mul_pow, hr_sq]
          rw [him_eq]
          ring
      _ = (Fintype.card κ : ℝ) ^ (1 - p / 2) * hsNormSq D *
            ∑ a : ι, ∑ b : ι, ‖U a b‖ ^ (p - 2) *
              (‖(U * C) a b‖ ^ 2 +
                (p - 2) * (Complex.exp (Complex.I * (θ : ℂ)) * (U * C) a b *
                  star (entryPhase U a b)).im ^ 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          simp_rw [← mul_assoc]
          have hpull :
              (∑ k : κ, ∑ l : κ,
                (Fintype.card κ : ℝ) ^ (1 - p / 2) * ‖U a b‖ ^ (p - 2) * ‖(H * D) k l‖ ^ 2 *
                  (‖(U * C) a b‖ ^ 2 +
                    (p - 2) * (Complex.exp (Complex.I * (θ : ℂ)) * (U * C) a b *
                      star (entryPhase U a b)).im ^ 2)) =
              (Fintype.card κ : ℝ) ^ (1 - p / 2) * ‖U a b‖ ^ (p - 2) *
                (∑ k : κ, ∑ l : κ, ‖(H * D) k l‖ ^ 2) *
                (‖(U * C) a b‖ ^ 2 +
                  (p - 2) * (Complex.exp (Complex.I * (θ : ℂ)) * (U * C) a b *
                    star (entryPhase U a b)).im ^ 2) := by
            simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
          rw [hpull, hHD_hs]
          ring
  · simp only [Fintype.sum_prod_type]
    calc ∑ a : ι, ∑ k : κ, ∑ b : ι, ∑ l : κ,
            ‖(U ⊗ₖ H) (a, k) (b, l)‖ ^ (p - 2) *
              (star ((U ⊗ₖ H) (a, k) (b, l)) *
                ((U ⊗ₖ H) * ((C ⊗ₖ D) * (C ⊗ₖ D))) (a, k) (b, l)).re
        = ∑ a : ι, ∑ b : ι,
            (Fintype.card κ : ℝ) ^ (1 - p / 2) * ‖U a b‖ ^ (p - 2) *
              (star (U a b) * (U * (C * C)) a b *
                ∑ k : κ, ∑ l : κ, star (H k l) * (H * (D * D)) k l).re := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          have hinner :
              (∑ k : κ, ∑ l : κ,
                ‖(U ⊗ₖ H) (a, k) (b, l)‖ ^ (p - 2) *
                  (star ((U ⊗ₖ H) (a, k) (b, l)) *
                    ((U ⊗ₖ H) * ((C ⊗ₖ D) * (C ⊗ₖ D))) (a, k) (b, l)).re) =
              (Fintype.card κ : ℝ) ^ (1 - p / 2) * ‖U a b‖ ^ (p - 2) *
                ∑ k : κ, ∑ l : κ,
                  (star (U a b) * (U * (C * C)) a b * (star (H k l) * (H * (D * D)) k l)).re := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [hnorm_pow a b k l, kronecker_mul_kronecker, kronecker_mul_kronecker,
              Matrix.kronecker_apply, Matrix.kronecker_apply, star_mul']
            congr 2
            ring
          rw [hinner]
          congr 1
          rw [Finset.mul_sum, Complex.re_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum, Complex.re_sum]
      _ = (Fintype.card κ : ℝ) ^ (1 - p / 2) * hsNormSq D *
            ∑ a : ι, ∑ b : ι, ‖U a b‖ ^ (p - 2) * (star (U a b) * (U * (C * C)) a b).re := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [hacc_H, mul_comm _ (hsNormSq D : ℂ), Complex.re_ofReal_mul]
          ring

end KroneckerFactorization

/-! ## Zero-entry two-column real rotation paths -/

section ZeroEntryPaths

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Real two-column Givens rotation acting on columns `q₀ ≠ q₁` by angle `t`. -/
noncomputable def twoColRot (q₀ q₁ : ι) (t : ℝ) : Matrix ι ι ℂ :=
  Matrix.of fun r s =>
    if r = q₀ ∧ s = q₀ then (Real.cos t : ℂ)
    else if r = q₁ ∧ s = q₀ then (Real.sin t : ℂ)
    else if r = q₀ ∧ s = q₁ then -(Real.sin t : ℂ)
    else if r = q₁ ∧ s = q₁ then (Real.cos t : ℂ)
    else if r = s then 1 else 0

omit [Fintype ι] in
theorem twoColRot_zero {q₀ q₁ : ι} (hq : q₀ ≠ q₁) : twoColRot q₀ q₁ 0 = 1 := by
  ext r s
  simp only [twoColRot, Matrix.of_apply, Matrix.one_apply, Real.cos_zero, Real.sin_zero,
    Complex.ofReal_one, Complex.ofReal_zero, neg_zero]
  by_cases h1 : r = q₀ <;> by_cases h2 : s = q₀ <;>
    by_cases h3 : r = q₁ <;> by_cases h4 : s = q₁ <;>
    simp_all [hq.symm]

omit [Fintype ι] in
theorem continuous_twoColRot (q₀ q₁ : ι) : Continuous (twoColRot q₀ q₁) := by
  refine continuous_pi fun r => continuous_pi fun s => ?_
  change Continuous fun t : ℝ =>
    if r = q₀ ∧ s = q₀ then (Real.cos t : ℂ)
    else if r = q₁ ∧ s = q₀ then (Real.sin t : ℂ)
    else if r = q₀ ∧ s = q₁ then -(Real.sin t : ℂ)
    else if r = q₁ ∧ s = q₁ then (Real.cos t : ℂ)
    else if r = s then (1 : ℂ) else 0
  by_cases h1 : r = q₀ ∧ s = q₀
  · simp only [h1, ↓reduceIte]; exact Complex.continuous_ofReal.comp Real.continuous_cos
  · simp only [h1, ↓reduceIte]
    by_cases h2 : r = q₁ ∧ s = q₀
    · simp only [h2]; exact Complex.continuous_ofReal.comp Real.continuous_sin
    · simp only [h2, ↓reduceIte]
      by_cases h3 : r = q₀ ∧ s = q₁
      · simp only [h3]; exact (Complex.continuous_ofReal.comp Real.continuous_sin).neg
      · simp only [h3, ↓reduceIte]
        by_cases h4 : r = q₁ ∧ s = q₁
        · simp only [h4, ↓reduceIte]; exact Complex.continuous_ofReal.comp Real.continuous_cos
        · simp only [h4, ↓reduceIte]; exact continuous_const

omit [Fintype ι] in
theorem twoColRot_conjTranspose {q₀ q₁ : ι} (hq : q₀ ≠ q₁) (t : ℝ) :
    (twoColRot q₀ q₁ t)ᴴ = twoColRot q₀ q₁ (-t) := by
  have hsc : star (Real.cos t : ℂ) = (Real.cos t : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  have hss : star (Real.sin t : ℂ) = (Real.sin t : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  ext r s
  simp only [Matrix.conjTranspose_apply, twoColRot, Matrix.of_apply, Real.cos_neg, Real.sin_neg,
    Complex.ofReal_neg, neg_neg, apply_ite star, star_neg, hsc, hss, star_one, star_zero]
  by_cases hrs : r = s
  · subst hrs
    by_cases hr0 : r = q₀ <;> by_cases hr1 : r = q₁ <;> simp_all [hq.symm]
  · have hsr : s ≠ r := Ne.symm hrs
    by_cases hr0 : r = q₀ <;> by_cases hs0 : s = q₀ <;>
      by_cases hr1 : r = q₁ <;> by_cases hs1 : s = q₁ <;>
      simp_all [hq.symm]

theorem mul_twoColRot_apply (W : Matrix ι ι ℂ) {q₀ q₁ : ι} (hq : q₀ ≠ q₁) (t : ℝ) (i j : ι) :
    (W * twoColRot q₀ q₁ t) i j =
      if j = q₀ then (Real.cos t : ℂ) * W i q₀ + (Real.sin t : ℂ) * W i q₁
      else if j = q₁ then -(Real.sin t : ℂ) * W i q₀ + (Real.cos t : ℂ) * W i q₁
      else W i j := by
  rw [Matrix.mul_apply]
  by_cases hj0 : j = q₀
  · subst j
    simp only [↓reduceIte]
    have hterm : ∀ k : ι, W i k * twoColRot q₀ q₁ t k q₀ =
        (if k = q₀ then (Real.cos t : ℂ) * W i q₀ else 0) +
        (if k = q₁ then (Real.sin t : ℂ) * W i q₁ else 0) := by
      intro k
      by_cases hk0 : k = q₀
      · subst k; simp [twoColRot, hq, mul_comm]
      · by_cases hk1 : k = q₁
        · subst k; simp [twoColRot, hk0, mul_comm]
        · simp [twoColRot, hk0, hk1]
    simp_rw [hterm]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · by_cases hj1 : j = q₁
    · subst j
      simp only [hj0, ↓reduceIte]
      have hterm : ∀ k : ι, W i k * twoColRot q₀ q₁ t k q₁ =
          (if k = q₀ then -(Real.sin t : ℂ) * W i q₀ else 0) +
          (if k = q₁ then (Real.cos t : ℂ) * W i q₁ else 0) := by
        intro k
        by_cases hk0 : k = q₀
        · subst k; simp [twoColRot, hq, hq.symm, mul_comm]
        · by_cases hk1 : k = q₁
          · subst k; simp [twoColRot, hk0, mul_comm]
          · simp [twoColRot, hk0, hk1]
      simp_rw [hterm]
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · simp only [hj0, hj1, ↓reduceIte]
      rw [Finset.sum_eq_single j]
      · simp [twoColRot, hj0, hj1]
      · intro k _ hkj; simp [twoColRot, hj0, hj1, hkj]
      · intro h; exact (h (Finset.mem_univ _)).elim

theorem twoColRot_mem_unitaryGroup {q₀ q₁ : ι} (hq : q₀ ≠ q₁) (t : ℝ) :
    twoColRot q₀ q₁ t ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change twoColRot q₀ q₁ t * (twoColRot q₀ q₁ t)ᴴ = 1
  rw [twoColRot_conjTranspose hq t]
  have htrig : Complex.cos (t : ℂ) * Complex.cos (t : ℂ) +
      Complex.sin (t : ℂ) * Complex.sin (t : ℂ) = 1 := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_add, ← sq, ← sq, Real.cos_sq_add_sin_sq, Complex.ofReal_one]
  ext r s
  rw [mul_twoColRot_apply _ hq (-t) r s, Matrix.one_apply]
  by_cases hs0 : s = q₀
  · subst s
    by_cases hr0 : r = q₀
    · subst r
      simp only [twoColRot, Matrix.of_apply, ↓reduceIte, hq, hq.symm,
        and_true, and_false, Real.cos_neg, Real.sin_neg, Complex.ofReal_cos, Complex.ofReal_sin,
        Complex.ofReal_neg]
      linear_combination htrig
    · by_cases hr1 : r = q₁
      · subst r
        simp only [twoColRot, Matrix.of_apply, ↓reduceIte, hq.symm,
          and_true, and_false, Real.cos_neg, Real.sin_neg, Complex.ofReal_cos, Complex.ofReal_sin,
          Complex.ofReal_neg]
        ring
      · simp [twoColRot, hr0, hr1]
  · by_cases hs1 : s = q₁
    · subst s
      by_cases hr0 : r = q₀
      · subst r
        simp only [twoColRot, Matrix.of_apply, ↓reduceIte, hq, hq.symm,
          and_true, and_false, Real.cos_neg, Real.sin_neg, Complex.ofReal_cos, Complex.ofReal_sin,
          Complex.ofReal_neg]
        ring
      · by_cases hr1 : r = q₁
        · subst r
          simp only [twoColRot, Matrix.of_apply, ↓reduceIte, hq.symm,
            and_true, and_false, Real.cos_neg, Real.sin_neg, Complex.ofReal_cos, Complex.ofReal_sin,
            Complex.ofReal_neg]
          linear_combination htrig
        · simp [twoColRot, hs0, hr0, hr1]
    · simp only [twoColRot, Matrix.of_apply, hs0, hs1, ↓reduceIte, and_false]

private lemma hasDerivAt_rot_entry (a b : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (Real.cos s : ℂ) * a + (Real.sin s : ℂ) * b)
      (-(Real.sin t : ℂ) * a + (Real.cos t : ℂ) * b) t := by
  have hcos : HasDerivAt (fun s : ℝ => (Real.cos s : ℂ)) (-(Real.sin t : ℂ)) t := by
    have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (Real.hasDerivAt_cos t)
    simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_neg] using h
  have hsin : HasDerivAt (fun s : ℝ => (Real.sin s : ℂ)) (Real.cos t : ℂ) t := by
    have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (Real.hasDerivAt_sin t)
    simpa only [Function.comp_def, Complex.ofRealCLM_apply] using h
  exact (hcos.mul_const a).add (hsin.mul_const b)

private lemma hasDerivAt_rot_entry_deriv (a b : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => -(Real.sin s : ℂ) * a + (Real.cos s : ℂ) * b)
      (-((Real.cos t : ℂ) * a + (Real.sin t : ℂ) * b)) t := by
  have hcos : HasDerivAt (fun s : ℝ => (Real.cos s : ℂ)) (-(Real.sin t : ℂ)) t := by
    have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (Real.hasDerivAt_cos t)
    simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_neg] using h
  have hsin : HasDerivAt (fun s : ℝ => (Real.sin s : ℂ)) (Real.cos t : ℂ) t := by
    have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (Real.hasDerivAt_sin t)
    simpa only [Function.comp_def, Complex.ofRealCLM_apply] using h
  have h1 := ((hsin.neg).mul_const a).add (hcos.mul_const b)
  convert h1 using 1
  ring

/-- Quadratic bound on the symmetric second difference of `t ↦ ‖cos t * a + sin t * b‖ ^ p`
whenever `a ≠ 0`. -/
private lemma symmetric_second_diff_bound_of_ne_zero (p : ℝ) {a b : ℂ} (ha : a ≠ 0) :
    ∃ M > 0, ∃ δ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) δ,
      |‖(Real.cos t : ℂ) * a + (Real.sin t : ℂ) * b‖ ^ p +
        ‖(Real.cos (-t) : ℂ) * a + (Real.sin (-t) : ℂ) * b‖ ^ p - 2 * ‖a‖ ^ p| ≤
      M * t ^ 2 := by
  let w : ℝ → ℂ := fun s => (Real.cos s : ℂ) * a + (Real.sin s : ℂ) * b
  let w' : ℝ → ℂ := fun s => -(Real.sin s : ℂ) * a + (Real.cos s : ℂ) * b
  let h : ℝ → ℝ := fun s => ‖w s‖ ^ p
  let h' : ℝ → ℝ := fun s => p * (‖w s‖ ^ 2) ^ (p / 2 - 1) * (star (w s) * w' s).re
  have hw : ∀ t, HasDerivAt w (w' t) t := fun t => hasDerivAt_rot_entry a b t
  have hw' : ∀ t, HasDerivAt w' (-w t) t := fun t => hasDerivAt_rot_entry_deriv a b t
  have hw0 : w 0 = a := by simp [w]
  have hq : ∀ t, HasDerivAt (fun s => ‖w s‖ ^ 2) (2 * (star (w t) * w' t).re) t :=
    fun t => hasDerivAt_norm_sq_curve (hw t)
  have hq' : HasDerivAt (fun s => 2 * (star (w s) * w' s).re)
      (2 * (‖w' 0‖ ^ 2 + (star (w 0) * (-w 0)).re)) 0 :=
    hasDerivAt_norm_sq_deriv_curve (hw 0) (hw' 0)
  have hq0_pos : 0 < ‖w 0‖ ^ 2 := by rw [hw0]; exact sq_pos_of_pos (norm_pos_iff.mpr ha)
  have hev_pos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < ‖w t‖ ^ 2 :=
    (hq 0).continuousAt.eventually (lt_mem_nhds hq0_pos)
  have hh_deriv : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt h (h' t) t := by
    filter_upwards [hev_pos] with t ht
    have hfun : h = fun s => (‖w s‖ ^ 2) ^ (p / 2) := by
      funext s
      dsimp [h]
      rw [← Real.rpow_two ‖w s‖, ← Real.rpow_mul (norm_nonneg _)]
      congr 1; ring
    rw [hfun]
    have hcomp : HasDerivAt (fun s => (‖w s‖ ^ 2) ^ (p / 2))
        ((p / 2) * (‖w t‖ ^ 2) ^ (p / 2 - 1) * (2 * (star (w t) * w' t).re)) t := by
      simpa only [Function.comp_def] using
        (Real.hasDerivAt_rpow_const (p := p / 2) (Or.inl (ne_of_gt ht))).comp t (hq t)
    convert hcomp using 1
    dsimp only [h']
    ring
  have hh'_deriv : DifferentiableAt ℝ h' 0 := by
    have h1 : DifferentiableAt ℝ (fun s => (‖w s‖ ^ 2) ^ (p / 2 - 1)) 0 := by
      have hd := (Real.hasDerivAt_rpow_const (p := p / 2 - 1)
        (Or.inl (ne_of_gt hq0_pos))).comp 0 (hq 0)
      exact (by simpa only [Function.comp_def] using hd :
        HasDerivAt (fun s => (‖w s‖ ^ 2) ^ (p / 2 - 1)) _ 0).differentiableAt
    have h2 : DifferentiableAt ℝ (fun s => 2 * (star (w s) * w' s).re) 0 := hq'.differentiableAt
    have heq : h' = fun s => (p / 2) * ((‖w s‖ ^ 2) ^ (p / 2 - 1) * (2 * (star (w s) * w' s).re)) := by
      funext s; dsimp [h']; ring
    rw [heq]
    exact (h1.mul h2).const_mul (p / 2)
  let d2 : ℝ := deriv h' 0
  have hd2 : HasDerivAt h' d2 0 := hh'_deriv.hasDerivAt
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hd2
  have hbd_slope : ∀ᶠ s in 𝓝[≠] (0 : ℝ), |s⁻¹ * (h' s - h' 0)| < |d2| + 1 := by
    have hlt : ∀ᶠ y in 𝓝 d2, |y| < |d2| + 1 :=
      continuous_abs.continuousAt.eventually (gt_mem_nhds (by linarith))
    have h1 := hslope.eventually hlt
    filter_upwards [h1] with s hs
    simpa [smul_eq_mul] using hs
  rw [eventually_nhdsWithin_iff] at hbd_slope
  have hall : ∀ᶠ s in 𝓝 (0 : ℝ),
      HasDerivAt h (h' s) s ∧ (s ≠ 0 → |s⁻¹ * (h' s - h' 0)| < |d2| + 1) :=
    hh_deriv.and hbd_slope
  rcases Metric.eventually_nhds_iff.mp hall with ⟨δ, hδ, hball⟩
  refine ⟨2 * (|d2| + 1), by positivity, δ, hδ, fun t ht => ?_⟩
  let g : ℝ → ℝ := fun s => h s + h (-s) - 2 * h 0
  have hg_deriv : ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivAt g (h' s - h' (-s)) s := by
    intro s hs
    have hd1 : dist s 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]; linarith [hs.2, ht.2]
    have hd2' : dist (-s) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_neg, abs_of_nonneg hs.1]; linarith [hs.2, ht.2]
    have h1 := (hball hd1).1
    have h2 : HasDerivAt (fun u => h (-u)) (-h' (-s)) s := by
      have hc := (hball hd2').1.comp s (hasDerivAt_neg s)
      simpa only [Function.comp_def, mul_neg, mul_one] using hc
    have h3 := (h1.add h2).sub_const (2 * h 0)
    rwa [← sub_eq_add_neg] at h3
  have hg_cont : ContinuousOn g (Set.Icc 0 t) :=
    fun s hs => (hg_deriv s hs).continuousAt.continuousWithinAt
  rcases exists_hasDerivAt_eq_slope g (fun s => h' s - h' (-s)) ht.1 hg_cont
      (fun s hs => hg_deriv s ⟨le_of_lt hs.1, le_of_lt hs.2⟩) with ⟨c, hc, hslope_eq⟩
  have hg0 : g 0 = 0 := by simp [g]; ring
  have hgt : g t = (h' c - h' (-c)) * t := by
    rw [hg0, sub_zero, sub_zero] at hslope_eq
    have hmul := congrArg (· * t) hslope_eq
    rw [div_mul_cancel₀ _ (ne_of_gt ht.1)] at hmul
    exact hmul.symm
  have hc_pos : 0 < c := hc.1
  have hcd1 : dist c 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hc_pos]; linarith [hc.2, ht.2]
  have hcd2 : dist (-c) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hc_pos]; linarith [hc.2, ht.2]
  have hb1 : |h' c - h' 0| ≤ (|d2| + 1) * c := by
    have h1 := (hball hcd1).2 (ne_of_gt hc_pos)
    rw [abs_mul, abs_inv, abs_of_pos hc_pos] at h1
    have h2 := mul_le_mul_of_nonneg_left (le_of_lt h1) (le_of_lt hc_pos)
    rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hc_pos), one_mul, mul_comm] at h2
  have hb2 : |h' (-c) - h' 0| ≤ (|d2| + 1) * c := by
    have h1 := (hball hcd2).2 (neg_ne_zero.mpr (ne_of_gt hc_pos))
    rw [abs_mul, abs_inv, abs_neg, abs_of_pos hc_pos] at h1
    have h2 := mul_le_mul_of_nonneg_left (le_of_lt h1) (le_of_lt hc_pos)
    rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hc_pos), one_mul, mul_comm] at h2
  have hdiff_bd : |h' c - h' (-c)| ≤ 2 * (|d2| + 1) * t := by
    have htri : |h' c - h' (-c)| ≤ |h' c - h' 0| + |h' (-c) - h' 0| := by
      have heq : h' c - h' (-c) = (h' c - h' 0) - (h' (-c) - h' 0) := by ring
      rw [heq]; exact abs_sub _ _
    have hct : c ≤ t := le_of_lt hc.2
    have hpos : 0 ≤ |d2| + 1 := by positivity
    nlinarith
  have hgt_eq : g t = ‖(Real.cos t : ℂ) * a + (Real.sin t : ℂ) * b‖ ^ p +
      ‖(Real.cos (-t) : ℂ) * a + (Real.sin (-t) : ℂ) * b‖ ^ p - 2 * ‖a‖ ^ p := by
    simp [g, h, w]
  rw [← hgt_eq, hgt, abs_mul, abs_of_pos ht.1]
  nlinarith [ht.1]

/-- Any unitary matrix with a zero entry fails to be a local maximizer of `E_p` for `0 < p < 2`. -/
theorem not_isLocalMaxOnUnitary_of_exists_zero {p : ℝ} (hp0 : 0 < p) (hp2 : p < 2)
    {W : Matrix ι ι ℂ} (hW : W ∈ Matrix.unitaryGroup ι ℂ)
    (hzero : ∃ i j, W i j = 0) :
    ¬ IsLocalMaxOnUnitary p W := by
  rintro ⟨_, hmax⟩
  rcases hzero with ⟨p₀, q₀, hW0⟩
  have hrow : ∑ j : ι, ‖W p₀ j‖ ^ 2 = 1 := unitary_row_normSq_sum hW p₀
  have hex : ∃ q₁ : ι, W p₀ q₁ ≠ 0 := by
    by_contra hall
    push Not at hall
    have : ∑ j : ι, ‖W p₀ j‖ ^ 2 = 0 := Finset.sum_eq_zero fun j _ => by simp [hall j]
    linarith
  rcases hex with ⟨q₁, hW1⟩
  have hq : q₀ ≠ q₁ := by intro h; subst h; exact hW1 hW0
  let γ : ℝ → Matrix ι ι ℂ := fun t => W * twoColRot q₀ q₁ t
  have hγ_unit : ∀ t, γ t ∈ Matrix.unitaryGroup ι ℂ := fun t =>
    Submonoid.mul_mem _ hW (twoColRot_mem_unitaryGroup hq t)
  have hγ_zero : γ 0 = W := by simp [γ, twoColRot_zero hq]
  have hγ_cont : Continuous γ := by
    have : γ = fun t => W * twoColRot q₀ q₁ t := rfl
    rw [this]
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [Matrix.mul_apply]
    exact continuous_finsetSum _ fun k _ =>
      continuous_const.mul (((continuous_apply j).comp ((continuous_apply k).comp (continuous_twoColRot q₀ q₁))))
  have hloc : IsLocalMax (fun t => entryEnergy p (γ t)) 0 := by
    have htend : Filter.Tendsto γ (𝓝 (0 : ℝ)) (𝓝[Matrix.unitaryGroup ι ℂ] W) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Filter.Eventually.of_forall hγ_unit)
      have ht := hγ_cont.continuousAt (x := (0 : ℝ)).tendsto
      rwa [hγ_zero] at ht
    have hev := htend.eventually hmax
    filter_upwards [hev] with t ht
    simpa only [hγ_zero] using ht
  -- Quadratic upper bound for the symmetric second difference of all nonzero entries
  have hentry_bd : ∀ i j : ι, W i j ≠ 0 →
      ∃ M > 0, ∃ δ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) δ,
        |‖γ t i j‖ ^ p + ‖γ (-t) i j‖ ^ p - 2 * ‖W i j‖ ^ p| ≤ M * t ^ 2 := by
    intro i j hne
    by_cases hj0 : j = q₀
    · subst j
      rcases symmetric_second_diff_bound_of_ne_zero p (b := W i q₁) hne with ⟨M, hM, δ, hδ, hbd⟩
      refine ⟨M, hM, δ, hδ, fun t ht => ?_⟩
      simpa [γ, mul_twoColRot_apply W hq] using hbd t ht
    · by_cases hj1 : j = q₁
      · subst j
        rcases symmetric_second_diff_bound_of_ne_zero p (b := -W i q₀) hne with ⟨M, hM, δ, hδ, hbd⟩
        refine ⟨M, hM, δ, hδ, fun t ht => ?_⟩
        have h1 : γ t i q₁ = (Real.cos t : ℂ) * W i q₁ + (Real.sin t : ℂ) * (-W i q₀) := by
          simp [γ, mul_twoColRot_apply W hq, hj0]; ring
        have h2 : γ (-t) i q₁ = (Real.cos (-t) : ℂ) * W i q₁ + (Real.sin (-t) : ℂ) * (-W i q₀) := by
          simp [γ, mul_twoColRot_apply W hq, hj0]; ring
        rw [h1, h2]; exact hbd t ht
      · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun t ht => ?_⟩
        simp only [γ, mul_twoColRot_apply W hq, hj0, hj1, ↓reduceIte]
        have : ‖W i j‖ ^ p + ‖W i j‖ ^ p - 2 * ‖W i j‖ ^ p = 0 := by ring
        rw [this, abs_zero]
        positivity
  -- Combine bounds across all pairs (i, j)
  choose M_fn hM_pos δ_fn hδ_pos hM_bd using fun (ij : {x : ι × ι // W x.1 x.2 ≠ 0}) =>
    hentry_bd ij.1.1 ij.1.2 ij.2
  let M : ℝ := 1 + ∑ ij : {x : ι × ι // W x.1 x.2 ≠ 0}, M_fn ij
  have hM : 0 < M := by
    have : 0 ≤ ∑ ij : {x : ι × ι // W x.1 x.2 ≠ 0}, M_fn ij :=
      Finset.sum_nonneg fun ij _ => le_of_lt (hM_pos ij)
    linarith
  have hev_all : ∀ᶠ t in 𝓝 (0 : ℝ),
      entryEnergy p (γ t) ≤ entryEnergy p W ∧
      entryEnergy p (γ (-t)) ≤ entryEnergy p W ∧
      ∀ ij : {x : ι × ι // W x.1 x.2 ≠ 0}, |t| < δ_fn ij := by
    have hloc_pos : ∀ᶠ t in 𝓝 (0 : ℝ), entryEnergy p (γ t) ≤ entryEnergy p W := by
      filter_upwards [hloc] with t ht
      simpa only [hγ_zero] using ht
    have hloc_neg : ∀ᶠ t in 𝓝 (0 : ℝ), entryEnergy p (γ (-t)) ≤ entryEnergy p W := by
      have h := (continuous_neg.tendsto (0 : ℝ)).eventually (by simpa only [neg_zero] using hloc_pos)
      exact h
    have hδ_ev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ ij : {x : ι × ι // W x.1 x.2 ≠ 0}, |t| < δ_fn ij := by
      rw [Filter.eventually_all]
      intro ij
      have h : ∀ᶠ t in 𝓝 (0 : ℝ), dist t 0 < δ_fn ij :=
        Metric.eventually_nhds_iff.mpr ⟨δ_fn ij, hδ_pos ij, fun _ hy => hy⟩
      filter_upwards [h] with t ht
      simpa [Real.dist_eq] using ht
    exact hloc_pos.and (hloc_neg.and hδ_ev)
  rcases Metric.eventually_nhds_iff.mp hev_all with ⟨η, hη, hη_ball⟩
  -- Pick small positive t so that 2 * ‖W p₀ q₁‖ ^ p * (t / 2) ^ p > M * t ^ 2
  have hC_pos : 0 < 2 * ‖W p₀ q₁‖ ^ p * ((2 : ℝ)⁻¹) ^ p := by
    have h1 : 0 < ‖W p₀ q₁‖ ^ p := Real.rpow_pos_of_pos (norm_pos_iff.mpr hW1) p
    have h2 : 0 < ((2 : ℝ)⁻¹) ^ p := Real.rpow_pos_of_pos (by norm_num) p
    positivity
  have htend0 : Filter.Tendsto (fun t : ℝ => t ^ (2 - p)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun t : ℝ => t ^ (2 - p)) 0 :=
      continuousAt_id.rpow_const (Or.inr (by linarith : (0 : ℝ) ≤ 2 - p))
    have ht := hcont.tendsto
    simp only [Real.zero_rpow (by linarith : 2 - p ≠ 0)] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      t < min η (Real.pi / 3) ∧ M * t ^ (2 - p) < 2 * ‖W p₀ q₁‖ ^ p * ((2 : ℝ)⁻¹) ^ p := by
    have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < min η (Real.pi / 3) :=
      (gt_mem_nhds (lt_min hη (by positivity : (0 : ℝ) < Real.pi / 3))).filter_mono
        nhdsWithin_le_nhds
    have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), M * t ^ (2 - p) < 2 * ‖W p₀ q₁‖ ^ p * ((2 : ℝ)⁻¹) ^ p := by
      have hM0 : M * 0 < 2 * ‖W p₀ q₁‖ ^ p * ((2 : ℝ)⁻¹) ^ p := by rwa [mul_zero]
      exact (htend0.const_mul M).eventually (gt_mem_nhds hM0)
    exact h1.and h2
  rcases (hsmall.and self_mem_nhdsWithin).exists with ⟨t, ⟨ht_lt, ht_gap⟩, ht_pos⟩
  have ht_η : t < η := lt_of_lt_of_le ht_lt (min_le_left _ _)
  have ht_pi3 : t < Real.pi / 3 := lt_of_lt_of_le ht_lt (min_le_right _ _)
  have hdist : dist t 0 < η := by rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]; exact ht_η
  rcases hη_ball hdist with ⟨hle1, hle2, hlt_δ⟩
  -- Lower bound E_p(γ t) + E_p(γ (-t)) - 2 E_p(W)
  have hsin_lb : t / 2 ≤ Real.sin t := by
    let φ : ℝ → ℝ := fun x => Real.sin x - x / 2
    have hφ_deriv : ∀ x, HasDerivAt φ (Real.cos x - 1 / 2) x := fun x => by
      have h1 := Real.hasDerivAt_sin x
      have h2 : HasDerivAt (fun u : ℝ => u / 2) (1 / 2) x := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id x).mul_const ((2 : ℝ)⁻¹)
      exact h1.sub h2
    have hφ_cont : ContinuousOn φ (Set.Icc 0 t) :=
      fun x _ => (hφ_deriv x).continuousAt.continuousWithinAt
    rcases exists_hasDerivAt_eq_slope φ (fun x => Real.cos x - 1 / 2) ht_pos hφ_cont
        (fun x _ => hφ_deriv x) with ⟨c, hc, hslope_eq⟩
    have hc_le : c ≤ Real.pi / 3 := le_of_lt (lt_trans hc.2 ht_pi3)
    have hcos_ge : 1 / 2 ≤ Real.cos c := by
      rw [← Real.cos_pi_div_three]
      exact Real.antitoneOn_cos ⟨le_of_lt hc.1, by linarith [Real.pi_pos]⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ hc_le
    have hnonneg : 0 ≤ (φ t - φ 0) / (t - 0) := by
      rw [← hslope_eq]; linarith
    have hφ0 : φ 0 = 0 := by simp [φ]
    have hφt : 0 ≤ φ t := by
      have hmul := mul_nonneg hnonneg (le_of_lt ht_pos)
      rw [hφ0, sub_zero, sub_zero, div_mul_cancel₀ _ (ne_of_gt ht_pos)] at hmul
      exact hmul
    dsimp [φ] at hφt
    linarith
  have hterm_lb : ∀ i j : ι,
      (‖γ t i j‖ ^ p + ‖γ (-t) i j‖ ^ p - 2 * ‖W i j‖ ^ p) ≥
        (if i = p₀ ∧ j = q₀ then 2 * ‖W p₀ q₁‖ ^ p * (t / 2) ^ p else 0) -
        (if h : W i j ≠ 0 then M_fn ⟨(i, j), h⟩ * t ^ 2 else 0) := by
    intro i j
    by_cases hWij : W i j = 0
    · simp only [hWij, ne_eq, not_true_eq_false, ↓reduceDIte, sub_zero, norm_zero,
        Real.zero_rpow (ne_of_gt hp0), mul_zero]
      by_cases hpq : i = p₀ ∧ j = q₀
      · rcases hpq with ⟨hi, hj⟩
        subst i
        subst j
        simp only [and_self, ↓reduceIte]
        have h1 : ‖γ t p₀ q₀‖ = Real.sin t * ‖W p₀ q₁‖ := by
          simp only [γ, mul_twoColRot_apply W hq, ↓reduceIte, hW0, mul_zero, zero_add, norm_mul,
            Complex.norm_real, Real.norm_of_nonneg (le_of_lt (lt_of_lt_of_le (half_pos ht_pos) hsin_lb))]
        have h2 : ‖γ (-t) p₀ q₀‖ = Real.sin t * ‖W p₀ q₁‖ := by
          simp only [γ, mul_twoColRot_apply W hq, ↓reduceIte, hW0, mul_zero, zero_add, Real.sin_neg,
            Complex.ofReal_neg, neg_mul, norm_neg, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (le_of_lt (lt_of_lt_of_le (half_pos ht_pos) hsin_lb))]
        rw [h1, h2, Real.mul_rpow (le_of_lt (lt_of_lt_of_le (half_pos ht_pos) hsin_lb)) (norm_nonneg _)]
        have hrpow_le : (t / 2) ^ p ≤ (Real.sin t) ^ p :=
          Real.rpow_le_rpow (le_of_lt (half_pos ht_pos)) hsin_lb (le_of_lt hp0)
        have hnorm_nn : 0 ≤ ‖W p₀ q₁‖ ^ p := Real.rpow_nonneg (norm_nonneg _) p
        nlinarith
      · simp only [hpq, ↓reduceIte]
        have h1 : 0 ≤ ‖γ t i j‖ ^ p := Real.rpow_nonneg (norm_nonneg _) p
        have h2 : 0 ≤ ‖γ (-t) i j‖ ^ p := Real.rpow_nonneg (norm_nonneg _) p
        linarith
    · have hpq : ¬ (i = p₀ ∧ j = q₀) := by rintro ⟨rfl, rfl⟩; exact hWij hW0
      have hite : (if h : W i j ≠ 0 then M_fn ⟨(i, j), h⟩ * t ^ 2 else 0) =
          M_fn ⟨(i, j), hWij⟩ * t ^ 2 := by simp [hWij]
      rw [hite]
      simp only [hpq, ↓reduceIte, zero_sub]
      have hδ_lt : t < δ_fn ⟨(i, j), hWij⟩ := by
        have := hlt_δ ⟨(i, j), hWij⟩
        rwa [abs_of_pos ht_pos] at this
      have habs := hM_bd ⟨(i, j), hWij⟩ t ⟨ht_pos, hδ_lt⟩
      dsimp only at habs
      linarith [(abs_le.mp habs).1]
  have hsum_lb :
      entryEnergy p (γ t) + entryEnergy p (γ (-t)) - 2 * entryEnergy p W ≥
        2 * ‖W p₀ q₁‖ ^ p * (t / 2) ^ p - M * t ^ 2 := by
    have hdiff :
        entryEnergy p (γ t) + entryEnergy p (γ (-t)) - 2 * entryEnergy p W =
          ∑ i : ι, ∑ j : ι, (‖γ t i j‖ ^ p + ‖γ (-t) i j‖ ^ p - 2 * ‖W i j‖ ^ p) := by
      unfold entryEnergy
      simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hdiff]
    have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hterm_lb i j
    simp_rw [Finset.sum_sub_distrib] at h1
    have hterm1 :
        (∑ i : ι, ∑ j : ι, if i = p₀ ∧ j = q₀ then 2 * ‖W p₀ q₁‖ ^ p * (t / 2) ^ p else 0) =
        2 * ‖W p₀ q₁‖ ^ p * (t / 2) ^ p := by
      rw [Finset.sum_eq_single p₀]
      · rw [Finset.sum_eq_single q₀]
        · simp
        · intro j _ hj; simp [hj]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro i _ hi; simp [hi]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hterm2 :
        (∑ i : ι, ∑ j : ι, if h : W i j ≠ 0 then M_fn ⟨(i, j), h⟩ * t ^ 2 else 0) ≤
        M * t ^ 2 := by
      have heq :
          (∑ i : ι, ∑ j : ι, if h : W i j ≠ 0 then M_fn ⟨(i, j), h⟩ * t ^ 2 else 0) =
          (∑ ij : {x : ι × ι // W x.1 x.2 ≠ 0}, M_fn ij) * t ^ 2 := by
        rw [Finset.sum_mul, ← Fintype.sum_prod_type']
        have hfilt :
            (∑ x : ι × ι, if h : W x.1 x.2 ≠ 0 then M_fn ⟨x, h⟩ * t ^ 2 else 0) =
              ∑ x ∈ Finset.univ.filter (fun x : ι × ι => W x.1 x.2 ≠ 0),
                if h : W x.1 x.2 ≠ 0 then M_fn ⟨x, h⟩ * t ^ 2 else 0 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hx : W x.1 x.2 ≠ 0 <;> simp [hx]
        rw [hfilt]
        symm
        refine Finset.sum_nbij (fun ij : {x : ι × ι // W x.1 x.2 ≠ 0} => ij.1)
          (fun ij _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ij.2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun x hx => ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
          (fun ij _ => by simp [ij.2])
      rw [heq]
      have hsq : 0 ≤ t ^ 2 := sq_nonneg t
      dsimp [M]
      nlinarith
    simp_rw [Finset.sum_sub_distrib]
    linarith
  have hpos_rhs : 0 < 2 * ‖W p₀ q₁‖ ^ p * (t / 2) ^ p - M * t ^ 2 := by
    have hpow_split : t ^ 2 = t ^ p * t ^ (2 - p) := by
      rw [← Real.rpow_add ht_pos, add_sub_cancel, Real.rpow_two]
    have hdiv : (t / 2) ^ p = t ^ p * ((2 : ℝ)⁻¹) ^ p := by
      rw [div_eq_mul_inv, Real.mul_rpow (le_of_lt ht_pos) (by norm_num)]
    rw [hdiv, hpow_split]
    have htp : 0 < t ^ p := Real.rpow_pos_of_pos ht_pos p
    have : 2 * ‖W p₀ q₁‖ ^ p * (t ^ p * ((2 : ℝ)⁻¹) ^ p) - M * (t ^ p * t ^ (2 - p)) =
        t ^ p * (2 * ‖W p₀ q₁‖ ^ p * ((2 : ℝ)⁻¹) ^ p - M * t ^ (2 - p)) := by ring
    rw [this]
    exact mul_pos htp (sub_pos.mpr ht_gap)
  linarith

/-- First-order one-sided increase in `E_1`: every unitary with a zero entry admits an explicit
smooth unitary path along which `(E_1(γ t) - E_1(W)) / t → L` as `t → 0+` for some `L > 0`. -/
theorem exists_oneSided_firstOrder_increase_of_zero
    {W : Matrix ι ι ℂ} (hW : W ∈ Matrix.unitaryGroup ι ℂ)
    (hzero : ∃ i j, W i j = 0) :
    ∃ γ : ℝ → Matrix ι ι ℂ,
      Continuous γ ∧ (∀ t, γ t ∈ Matrix.unitaryGroup ι ℂ) ∧ γ 0 = W ∧
      ∃ L > 0, Filter.Tendsto (fun t => (entryEnergy 1 (γ t) - entryEnergy 1 W) / t)
        (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  rcases hzero with ⟨p₀, q₀, hW0⟩
  have hrow : ∑ j : ι, ‖W p₀ j‖ ^ 2 = 1 := unitary_row_normSq_sum hW p₀
  have hex : ∃ q₁ : ι, W p₀ q₁ ≠ 0 := by
    by_contra hall
    push Not at hall
    have : ∑ j : ι, ‖W p₀ j‖ ^ 2 = 0 := Finset.sum_eq_zero fun j _ => by simp [hall j]
    linarith
  rcases hex with ⟨q₁, hW1⟩
  have hq : q₀ ≠ q₁ := by intro h; subst h; exact hW1 hW0
  let γp : ℝ → Matrix ι ι ℂ := fun t => W * twoColRot q₀ q₁ t
  let γm : ℝ → Matrix ι ι ℂ := fun t => W * twoColRot q₀ q₁ (-t)
  have hγp_cont : Continuous γp := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [γp, Matrix.mul_apply]
    exact continuous_finsetSum _ fun k _ =>
      continuous_const.mul (((continuous_apply j).comp ((continuous_apply k).comp (continuous_twoColRot q₀ q₁))))
  have hγm_cont : Continuous γm := hγp_cont.comp continuous_neg
  have hsin_lim : Filter.Tendsto (fun t : ℝ => Real.sin t / t) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h := hasDerivAt_iff_tendsto_slope_zero.mp (Real.hasDerivAt_sin 0)
    rw [Real.sin_zero, Real.cos_zero] at h
    have h' := h.mono_left (nhdsWithin_mono 0 fun x (hx : 0 < x) => ne_of_gt hx)
    refine h'.congr' (Filter.Eventually.of_forall fun t => ?_)
    simp [div_eq_inv_mul]
  -- Compute the right-hand derivative of each entry norm for both γp and γm
  have hentry_lim : ∀ i j : ι,
      ∃ dp dm : ℝ,
        Filter.Tendsto (fun t => (‖γp t i j‖ - ‖W i j‖) / t) (𝓝[>] (0 : ℝ)) (𝓝 dp) ∧
        Filter.Tendsto (fun t => (‖γm t i j‖ - ‖W i j‖) / t) (𝓝[>] (0 : ℝ)) (𝓝 dm) ∧
        dp + dm ≥ (if i = p₀ ∧ j = q₀ then 2 * ‖W p₀ q₁‖ else 0) := by
    intro i j
    by_cases hWij : W i j = 0
    · by_cases hj0 : j = q₀
      · subst j
        refine ⟨‖W i q₁‖, ‖W i q₁‖, ?_, ?_, ?_⟩
        · have hlim := hsin_lim.mul_const ‖W i q₁‖
          rw [one_mul] at hlim
          refine hlim.congr' ?_
          filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < Real.pi by positivity)] with t ht
          have hsin_pos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
          simp only [γp, mul_twoColRot_apply W hq, ↓reduceIte, hWij, mul_zero, zero_add, norm_zero,
            sub_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hsin_pos)]
          ring
        · have hlim := hsin_lim.mul_const ‖W i q₁‖
          rw [one_mul] at hlim
          refine hlim.congr' ?_
          filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < Real.pi by positivity)] with t ht
          have hsin_pos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
          simp only [γm, mul_twoColRot_apply W hq, ↓reduceIte, hWij, mul_zero, zero_add, norm_zero,
            sub_zero, Real.sin_neg, Complex.ofReal_neg, neg_mul, norm_neg, norm_mul,
            Complex.norm_real, Real.norm_of_nonneg (le_of_lt hsin_pos)]
          ring
        · split_ifs with h
          · rcases h with ⟨rfl, _⟩; linarith
          · linarith [norm_nonneg (W i q₁)]
      · by_cases hj1 : j = q₁
        · subst j
          have hne : ¬ (i = p₀ ∧ q₁ = q₀) := fun h => hq h.2.symm
          refine ⟨‖W i q₀‖, ‖W i q₀‖, ?_, ?_, ?_⟩
          · have hlim := hsin_lim.mul_const ‖W i q₀‖
            rw [one_mul] at hlim
            refine hlim.congr' ?_
            filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < Real.pi by positivity)] with t ht
            have hsin_pos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
            simp only [γp, mul_twoColRot_apply W hq, hj0, ↓reduceIte, hWij, mul_zero, add_zero,
              norm_zero, sub_zero, neg_mul, norm_neg, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (le_of_lt hsin_pos)]
            ring
          · have hlim := hsin_lim.mul_const ‖W i q₀‖
            rw [one_mul] at hlim
            refine hlim.congr' ?_
            filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < Real.pi by positivity)] with t ht
            have hsin_pos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
            simp only [γm, mul_twoColRot_apply W hq, hj0, ↓reduceIte, hWij, mul_zero, add_zero,
              norm_zero, sub_zero, Real.sin_neg, Complex.ofReal_neg, neg_neg, norm_mul,
              Complex.norm_real, Real.norm_of_nonneg (le_of_lt hsin_pos)]
            ring
          · simp only [hne, ↓reduceIte]; linarith [norm_nonneg (W i q₀)]
        · have hne : ¬ (i = p₀ ∧ j = q₀) := fun h => hj0 h.2
          refine ⟨0, 0, ?_, ?_, by simp [hne]⟩
          · refine tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun t => ?_)
            simp [γp, mul_twoColRot_apply W hq, hj0, hj1]
          · refine tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun t => ?_)
            simp [γm, mul_twoColRot_apply W hq, hj0, hj1]
    · -- Nonzero entry: differentiable at 0, so right-hand derivatives cancel: dp + dm = 0
      have hne_pq : ¬ (i = p₀ ∧ j = q₀) := by rintro ⟨rfl, rfl⟩; exact hWij hW0
      have hdiff : DifferentiableAt ℝ (fun t => ‖γp t i j‖) 0 := by
        have hcomp : ∀ t, ‖γp t i j‖ = (‖γp t i j‖ ^ 2) ^ ((1 : ℝ) / 2) := fun t => by
          rw [← Real.rpow_two ‖γp t i j‖, ← Real.rpow_mul (norm_nonneg _)]
          norm_num
        have hfn : (fun t => ‖γp t i j‖) = fun t => (‖γp t i j‖ ^ 2) ^ ((1 : ℝ) / 2) :=
          funext hcomp
        rw [hfn]
        have hpos : 0 < ‖γp 0 i j‖ ^ 2 := by
          rw [show γp 0 = W by simp [γp, twoColRot_zero hq]]
          exact sq_pos_of_pos (norm_pos_iff.mpr hWij)
        have hq_diff : DifferentiableAt ℝ (fun t => ‖γp t i j‖ ^ 2) 0 := by
          by_cases hj0 : j = q₀
          · subst j
            have heq : (fun t => γp t i q₀) =
                fun t => (Real.cos t : ℂ) * W i q₀ + (Real.sin t : ℂ) * W i q₁ :=
              funext fun t => by simp [γp, mul_twoColRot_apply W hq]
            rw [show (fun t => ‖γp t i q₀‖ ^ 2) = fun t => ‖(Real.cos t : ℂ) * W i q₀ + (Real.sin t : ℂ) * W i q₁‖ ^ 2 from
              funext fun t => by rw [congrFun heq t]]
            exact (hasDerivAt_norm_sq_curve (hasDerivAt_rot_entry (W i q₀) (W i q₁) 0)).differentiableAt
          · by_cases hj1 : j = q₁
            · subst j
              have heq : (fun t => γp t i q₁) =
                  fun t => (Real.cos t : ℂ) * W i q₁ + (Real.sin t : ℂ) * (-W i q₀) :=
                funext fun t => by simp [γp, mul_twoColRot_apply W hq, hj0]; ring
              rw [show (fun t => ‖γp t i q₁‖ ^ 2) = fun t => ‖(Real.cos t : ℂ) * W i q₁ + (Real.sin t : ℂ) * (-W i q₀)‖ ^ 2 from
                funext fun t => by rw [congrFun heq t]]
              exact (hasDerivAt_norm_sq_curve (hasDerivAt_rot_entry (W i q₁) (-W i q₀) 0)).differentiableAt
            · have heq : (fun t => ‖γp t i j‖ ^ 2) = fun _ => ‖W i j‖ ^ 2 :=
                funext fun t => by simp [γp, mul_twoColRot_apply W hq, hj0, hj1]
              rw [heq]; exact differentiableAt_const _
        have hhd := (Real.hasDerivAt_rpow_const (p := (1 : ℝ) / 2)
          (Or.inl (ne_of_gt hpos))).comp 0 hq_diff.hasDerivAt
        exact (by simpa only [Function.comp_def] using hhd :
          HasDerivAt (fun t => (‖γp t i j‖ ^ 2) ^ ((1 : ℝ) / 2)) _ 0).differentiableAt
      let d : ℝ := deriv (fun t => ‖γp t i j‖) 0
      have hd : HasDerivAt (fun t => ‖γp t i j‖) d 0 := hdiff.hasDerivAt
      have hd_neg : HasDerivAt (fun t => ‖γm t i j‖) (-d) 0 := by
        have hd0 : HasDerivAt (fun t => ‖γp t i j‖) d (-0) := by simpa only [neg_zero] using hd
        have h := hd0.comp 0 (hasDerivAt_neg (0 : ℝ))
        simpa only [γm, γp, Function.comp_def, mul_neg, mul_one] using h
      refine ⟨d, -d, ?_, ?_, by simp [hne_pq]⟩
      · have h := (hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left
          (nhdsWithin_mono 0 fun x (hx : 0 < x) => ne_of_gt hx)
        refine h.congr' (Filter.Eventually.of_forall fun t => ?_)
        simp [γp, twoColRot_zero hq, div_eq_inv_mul]
      · have h := (hasDerivAt_iff_tendsto_slope_zero.mp hd_neg).mono_left
          (nhdsWithin_mono 0 fun x (hx : 0 < x) => ne_of_gt hx)
        refine h.congr' (Filter.Eventually.of_forall fun t => ?_)
        simp [γm, twoColRot_zero hq, div_eq_inv_mul]
  choose dp dm hdp hdm hsum_ge using hentry_lim
  let Lp : ℝ := ∑ i : ι, ∑ j : ι, dp i j
  let Lm : ℝ := ∑ i : ι, ∑ j : ι, dm i j
  have hLp_lim : Filter.Tendsto (fun t => (entryEnergy 1 (γp t) - entryEnergy 1 W) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 Lp) := by
    have hsum := tendsto_finsetSum Finset.univ fun i _ =>
      tendsto_finsetSum Finset.univ fun j _ => hdp i j
    refine hsum.congr' (Filter.Eventually.of_forall fun t => ?_)
    unfold entryEnergy
    simp only [Real.rpow_one]
    simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_div]
  have hLm_lim : Filter.Tendsto (fun t => (entryEnergy 1 (γm t) - entryEnergy 1 W) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 Lm) := by
    have hsum := tendsto_finsetSum Finset.univ fun i _ =>
      tendsto_finsetSum Finset.univ fun j _ => hdm i j
    refine hsum.congr' (Filter.Eventually.of_forall fun t => ?_)
    unfold entryEnergy
    simp only [Real.rpow_one]
    simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_div]
  have hL_sum : 2 * ‖W p₀ q₁‖ ≤ Lp + Lm := by
    have h1 : Lp + Lm = ∑ i : ι, ∑ j : ι, (dp i j + dm i j) := by
      simp_rw [Lp, Lm, Finset.sum_add_distrib]
    rw [h1]
    calc 2 * ‖W p₀ q₁‖
        = ∑ i : ι, ∑ j : ι, if i = p₀ ∧ j = q₀ then 2 * ‖W p₀ q₁‖ else 0 := by
          rw [Finset.sum_eq_single p₀]
          · rw [Finset.sum_eq_single q₀]
            · simp
            · intro j _ hj; simp [hj]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro i _ hi; simp [hi]
          · intro h; exact (h (Finset.mem_univ _)).elim
      _ ≤ ∑ i : ι, ∑ j : ι, (dp i j + dm i j) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hsum_ge i j
  have hpos_sum : 0 < Lp + Lm := lt_of_lt_of_le (by positivity [norm_pos_iff.mpr hW1]) hL_sum
  by_cases hLp : 0 < Lp
  · exact ⟨γp, hγp_cont, fun t => Submonoid.mul_mem _ hW (twoColRot_mem_unitaryGroup hq t),
      by simp [γp, twoColRot_zero hq], Lp, hLp, hLp_lim⟩
  · exact ⟨γm, hγm_cont, fun t => Submonoid.mul_mem _ hW (twoColRot_mem_unitaryGroup hq (-t)),
      by simp [γm, twoColRot_zero hq], Lm, by linarith, hLm_lim⟩

end ZeroEntryPaths

/-! ## Takagi Hermitian basis and strict curvature gap theorems -/

section TakagiGap

/-- Unit-modulus phase that equals `entryPhase U i j` at nonzero entries and `1` at zero entries. -/
noncomputable def unitPhase {ι : Type*} (U : Matrix ι ι ℂ) (i j : ι) : ℂ :=
  if U i j = 0 then 1 else entryPhase U i j

theorem norm_unitPhase {ι : Type*} (U : Matrix ι ι ℂ) (i j : ι) : ‖unitPhase U i j‖ = 1 := by
  unfold unitPhase
  split_ifs with h
  · simp
  · exact norm_entryPhase_of_ne_zero h

theorem unitPhase_eq_entryPhase_of_ne_zero {ι : Type*} {U : Matrix ι ι ℂ} {i j : ι}
    (h : U i j ≠ 0) : unitPhase U i j = entryPhase U i j := by
  simp [unitPhase, h]

/-- Existence of a Takagi-aligned orthonormal Hermitian basis `{C_γ}` for every unitary `U ∈ U(n)`:
- each `C_γ` is Hermitian;
- `∑_γ ‖(U * C_γ) a b‖ ^ 2 = 1` for every `(a, b)`;
- `∑_γ C_γ * C_γ = n • 1`;
- each `(U * C_γ) a b * star (unitPhase U a b)` lies on the ray `e^{i φ_γ} ℝ`. -/
theorem exists_takagi_hermitianBasis {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    ∃ (C : Fin n × Fin n → Matrix (Fin n) (Fin n) ℂ) (φ : Fin n × Fin n → ℝ),
      (∀ γ, (C γ).IsHermitian) ∧
      (∀ a b, ∑ γ, ‖(U * C γ) a b‖ ^ 2 = 1) ∧
      (∑ γ, C γ * C γ = (n : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) ∧
      (∀ γ a b,
        ((U * C γ) a b * star (unitPhase U a b) * Complex.exp (-(Complex.I * (φ γ : ℂ)))).im = 0) := by
  let ι := Fin n × Fin n
  let V : Matrix ι ι ℂ :=
    Matrix.of fun p α => (U * hermitianBasis n α) p.1 p.2 * star (unitPhase U p.1 p.2)
  have hV_unit : Vᴴ * V = 1 := by
    ext α β
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, V, Matrix.of_apply,
      star_mul', star_star]
    have hph : ∀ p : ι, unitPhase U p.1 p.2 * star (unitPhase U p.1 p.2) = 1 := fun p => by
      rw [complex_mul_star_eq_norm_sq, norm_unitPhase]; norm_num
    calc ∑ p : ι, star ((U * hermitianBasis n α) p.1 p.2) * unitPhase U p.1 p.2 *
            ((U * hermitianBasis n β) p.1 p.2 * star (unitPhase U p.1 p.2))
        = ∑ p : ι, star ((U * hermitianBasis n α) p.1 p.2) * (U * hermitianBasis n β) p.1 p.2 := by
          refine Finset.sum_congr rfl fun p _ => ?_
          calc star ((U * hermitianBasis n α) p.1 p.2) * unitPhase U p.1 p.2 *
                ((U * hermitianBasis n β) p.1 p.2 * star (unitPhase U p.1 p.2))
              = (unitPhase U p.1 p.2 * star (unitPhase U p.1 p.2)) *
                  (star ((U * hermitianBasis n α) p.1 p.2) * (U * hermitianBasis n β) p.1 p.2) := by
                ring
            _ = _ := by rw [hph p, one_mul]
      _ = hsInner (U * hermitianBasis n α) (U * hermitianBasis n β) := by
          rw [hsInner_eq_sum, Fintype.sum_prod_type]
      _ = hsInner (hermitianBasis n α) (hermitianBasis n β) := hsInner_mul_left_unitary hU _ _
      _ = if α = β then 1 else 0 := hsInner_hermitianBasis n α β
  have hV_unit' : V * Vᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_unitaryGroup_iff'.mpr hV_unit)
  let K : Matrix ι ι ℂ := Vᵀ * V
  have hK_symm : Kᵀ = K := by
    simp [K, Matrix.transpose_mul]
  have hK_unit : Kᴴ * K = 1 := by
    have hVstar : Vᴴᵀ = V.map (starRingEnd ℂ) := by
      ext i j; simp
    have hVconj : (Vᵀ)ᴴ = V.map (starRingEnd ℂ) := by
      ext i j; simp
    have hVT_unit : Vᵀ * (Vᵀ)ᴴ = 1 := by
      have h := congrArg Matrix.transpose hV_unit
      rw [Matrix.transpose_mul, Matrix.transpose_one] at h
      calc Vᵀ * (Vᵀ)ᴴ
          = Vᵀ * Vᴴᵀ := by rw [hVconj, hVstar]
        _ = 1 := h
    have hVT_unit' : (Vᵀ)ᴴ * Vᵀ = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_unitaryGroup_iff.mpr hVT_unit)
    calc Kᴴ * K = (Vᴴ * (Vᵀ)ᴴ) * (Vᵀ * V) := by simp [K, Matrix.conjTranspose_mul]
      _ = Vᴴ * ((Vᵀ)ᴴ * Vᵀ) * V := by simp only [Matrix.mul_assoc]
      _ = Vᴴ * 1 * V := by rw [hVT_unit']
      _ = 1 := by rw [mul_one, hV_unit]
  let A : Matrix ι ι ℝ := K.map Complex.re
  let B : Matrix ι ι ℝ := K.map Complex.im
  have hA_symm : Aᵀ = A := by
    ext i j
    have hij := congrFun (congrFun hK_symm i) j
    simpa [A] using congrArg Complex.re hij
  have hB_symm : Bᵀ = B := by
    ext i j
    have hij := congrFun (congrFun hK_symm i) j
    simpa [B] using congrArg Complex.im hij
  have hK_split : ∀ i j, K i j = (A i j : ℂ) + Complex.I * (B i j : ℂ) := by
    intro i j
    apply Complex.ext <;> simp [A, B]
  have hK_herm_entry : ∀ i j, Kᴴ i j = (A i j : ℂ) - Complex.I * (B i j : ℂ) := by
    intro i j
    have hij : K j i = K i j := congrFun (congrFun hK_symm i) j
    simp only [Matrix.conjTranspose_apply, hij]
    rw [hK_split i j, star_add, star_mul', Complex.star_def, Complex.conj_ofReal,
      Complex.conj_ofReal, Complex.conj_I]
    ring
  have hAB_rel : A * A + B * B = 1 ∧ A * B = B * A := by
    constructor
    · ext i j
      have hij := congrFun (congrFun hK_unit i) j
      have hre := congrArg Complex.re hij
      simp only [Matrix.mul_apply, Matrix.one_apply, Matrix.add_apply] at hre ⊢
      have hsum : (∑ k : ι, Kᴴ i k * K k j).re =
          ∑ k : ι, (A i k * A k j + B i k * B k j) := by
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hK_herm_entry i k, hK_split k j]
        simp only [Complex.mul_re, Complex.sub_re, Complex.add_re, Complex.sub_im, Complex.add_im,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        ring
      rw [hsum, Finset.sum_add_distrib] at hre
      convert hre using 1
      by_cases h : i = j <;> simp [h]
    · ext i j
      have hij := congrFun (congrFun hK_unit i) j
      have him := congrArg Complex.im hij
      simp only [Matrix.mul_apply, Matrix.one_apply] at him ⊢
      have hsum : (∑ k : ι, Kᴴ i k * K k j).im =
          ∑ k : ι, (A i k * B k j - B i k * A k j) := by
        rw [Complex.im_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hK_herm_entry i k, hK_split k j]
        simp only [Complex.mul_im, Complex.mul_re, Complex.sub_re, Complex.add_re, Complex.sub_im,
          Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        ring
      rw [hsum, Finset.sum_sub_distrib] at him
      have h0 : (if i = j then (1 : ℂ) else 0).im = 0 := by split_ifs <;> simp
      rw [h0] at him
      linarith
  rcases exists_common_real_orthonormal_eigenbasis hA_symm hB_symm hAB_rel.2 with
    ⟨v, α, β, hv_orth, hvA, hvB⟩
  -- Build orthogonal matrix O_{γ, r} = v γ r
  let O : Matrix ι ι ℝ := Matrix.of fun γ r => v γ r
  have hO_row : O * Oᵀ = 1 := by
    ext γ δ
    simpa [O, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using hv_orth γ δ
  have hO_col : Oᵀ * O = 1 := by
    have hO_mem : O ∈ Matrix.unitaryGroup ι ℝ := by
      rw [Matrix.mem_unitaryGroup_iff]
      simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hO_row
    have hO_mem' := Matrix.mem_unitaryGroup_iff'.mp hO_mem
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hO_mem'
  have hv_col_orth : ∀ r s : ι, ∑ γ : ι, v γ r * v γ s = if r = s then 1 else 0 := by
    intro r s
    have h := congrFun (congrFun hO_col r) s
    simpa [O, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h
  -- Eigenvalues λ γ = α γ + i β γ lie on the unit circle
  have hlam_norm : ∀ γ : ι, ‖(⟨α γ, β γ⟩ : ℂ)‖ = 1 := by
    intro γ
    have hv_norm : ∑ r : ι, v γ r * v γ r = 1 := by simpa using hv_orth γ γ
    have hA2B2 : (A * A + B * B).mulVec (v γ) = (α γ ^ 2 + β γ ^ 2) • v γ := by
      rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hvA γ, hvB γ,
        Matrix.mulVec_smul, Matrix.mulVec_smul, hvA γ, hvB γ, smul_smul, smul_smul, ← add_smul,
        sq, sq]
    rw [hAB_rel.1, Matrix.one_mulVec] at hA2B2
    have hdot := congrArg (fun u => dotProduct (v γ) u) hA2B2
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul] at hdot
    have hsq1 : α γ ^ 2 + β γ ^ 2 = 1 := by
      have hdot' : ∑ r : ι, v γ r * v γ r = (α γ ^ 2 + β γ ^ 2) * ∑ r : ι, v γ r * v γ r := by
        conv_lhs => rw [hdot]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by ring
      rw [hv_norm, mul_one] at hdot'
      exact hdot'.symm
    have hnsq : ‖(⟨α γ, β γ⟩ : ℂ)‖ ^ 2 = 1 := by
      rw [norm_sq_eq_re_sq_add_im_sq]; exact hsq1
    nlinarith [norm_nonneg (⟨α γ, β γ⟩ : ℂ)]
  let φ : ι → ℝ := fun γ => Complex.arg (⟨α γ, β γ⟩ : ℂ) / 2
  have hφ_exp : ∀ γ : ι, Complex.exp (2 * Complex.I * (φ γ : ℂ)) = ⟨α γ, β γ⟩ := by
    intro γ
    have h := Complex.norm_mul_exp_arg_mul_I (⟨α γ, β γ⟩ : ℂ)
    rw [hlam_norm γ, Complex.ofReal_one, one_mul] at h
    rw [← h]
    congr 1
    simp only [φ, Complex.ofReal_div, Complex.ofReal_ofNat]
    ring
  let C : ι → Matrix (Fin n) (Fin n) ℂ :=
    fun γ => ∑ r : ι, (v γ r : ℂ) • hermitianBasis n r
  refine ⟨C, φ, ?_, ?_, ?_, ?_⟩
  · -- Hermiticity of each C γ
    intro γ
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Matrix.conjTranspose_smul, (hermitianBasis_isHermitian n r).eq, Complex.star_def,
      Complex.conj_ofReal]
  · -- Completeness ∑ γ, ‖(U * C γ) a b‖ ^ 2 = 1
    intro a b
    let Y : Matrix ι ι ℂ := V * (O.map Complex.ofReal)ᵀ
    have hY_unit : Y * Yᴴ = 1 := by
      have hOT_unit : (O.map Complex.ofReal)ᵀ * ((O.map Complex.ofReal)ᵀ)ᴴ = 1 := by
        ext r s
        have h := congrFun (congrFun hO_col r) s
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
          Matrix.map_apply, Matrix.one_apply, Complex.star_def, Complex.conj_ofReal] at h ⊢
        simp_rw [← Complex.ofReal_mul]
        rw [← Complex.ofReal_sum]
        have : ∑ x : ι, O x r * O x s = if r = s then 1 else 0 := by
          simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h
        rw [this]
        split_ifs <;> simp
      calc Y * Yᴴ = V * ((O.map Complex.ofReal)ᵀ * ((O.map Complex.ofReal)ᵀ)ᴴ) * Vᴴ := by
              simp only [Y, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = V * Vᴴ := by rw [hOT_unit, mul_one]
        _ = 1 := hV_unit'
    have hY_entry : ∀ γ : ι, Y (a, b) γ = (U * C γ) a b * star (unitPhase U a b) := by
      intro γ
      have hUC : (U * C γ) a b = ∑ r : ι, (v γ r : ℂ) * (U * hermitianBasis n r) a b := by
        simp only [C, Matrix.mul_sum, Matrix.sum_apply, Matrix.mul_smul, Matrix.smul_apply,
          smul_eq_mul]
      rw [hUC, Finset.sum_mul]
      simp only [Y, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, V, O,
        Matrix.of_apply]
      refine Finset.sum_congr rfl fun r _ => by ring
    have hdiag := congrFun (congrFun hY_unit (a, b)) (a, b)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hdiag
    have hsum_c : ((∑ γ : ι, ‖(U * C γ) a b‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [Complex.ofReal_sum]
      rw [← hdiag]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [hY_entry γ, complex_mul_star_eq_norm_sq, norm_mul, norm_star, norm_unitPhase, mul_one]
    exact Complex.ofReal_injective (by simpa using hsum_c)
  · -- Completeness ∑ γ, C γ * C γ = n • 1
    calc ∑ γ : ι, C γ * C γ
        = ∑ γ : ι, ∑ r : ι, ∑ s : ι,
            ((v γ r * v γ s : ℝ) : ℂ) • (hermitianBasis n r * hermitianBasis n s) := by
          refine Finset.sum_congr rfl fun γ _ => ?_
          dsimp only [C]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.ofReal_mul, mul_comm]
      _ = ∑ r : ι, ∑ s : ι,
            ((∑ γ : ι, v γ r * v γ s : ℝ) : ℂ) • (hermitianBasis n r * hermitianBasis n s) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [← Finset.sum_smul, ← Complex.ofReal_sum]
      _ = ∑ r : ι, hermitianBasis n r * hermitianBasis n r := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_eq_single r]
          · simp [hv_col_orth r r]
          · intro s _ hsr; simp [hv_col_orth r s, Ne.symm hsr]
          · intro h; exact (h (Finset.mem_univ _)).elim
      _ = (n : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
          simp_rw [← sq]
          exact sum_hermitianBasis_sq n
  · -- Takagi phase alignment: Im(y_γ(a,b) * exp(-i φ_γ)) = 0
    intro γ a b
    let vC : ι → ℂ := fun r => (v γ r : ℂ)
    let y : ι → ℂ := V.mulVec vC
    let w : ι → ℂ := fun p => y p * Complex.exp (-(Complex.I * (φ γ : ℂ)))
    have hy_entry : ∀ p : ι, y p = (U * C γ) p.1 p.2 * star (unitPhase U p.1 p.2) := by
      intro p
      simp only [y, Matrix.mulVec, dotProduct, V, Matrix.of_apply, vC, C, Matrix.mul_sum,
        Matrix.sum_apply, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => by ring
    have hKvC : K.mulVec vC = (⟨α γ, β γ⟩ : ℂ) • vC := by
      ext r
      have hA_r := congrFun (hvA γ) r
      have hB_r := congrFun (hvB γ) r
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hA_r hB_r ⊢
      calc ∑ s : ι, K r s * vC s
          = ∑ s : ι, ((A r s : ℂ) * (v γ s : ℂ) + Complex.I * ((B r s : ℂ) * (v γ s : ℂ))) := by
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [hK_split r s]; dsimp [vC]; ring
        _ = ((∑ s : ι, A r s * v γ s : ℝ) : ℂ) + Complex.I * ((∑ s : ι, B r s * v γ s : ℝ) : ℂ) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Complex.ofReal_sum, Complex.ofReal_sum]
            simp [Complex.ofReal_mul]
        _ = ((α γ * v γ r : ℝ) : ℂ) + Complex.I * ((β γ * v γ r : ℝ) : ℂ) := by
            rw [hA_r, hB_r]
        _ = (⟨α γ, β γ⟩ : ℂ) * (v γ r : ℂ) := by
            apply Complex.ext <;> simp
    have hsum_vC : ∑ r : ι, vC r * vC r = 1 := by
      have hv1 : ∑ r : ι, v γ r * v γ r = 1 := by simpa using hv_orth γ γ
      have : ((∑ r : ι, v γ r * v γ r : ℝ) : ℂ) = 1 := by rw [hv1, Complex.ofReal_one]
      simpa [vC, Complex.ofReal_sum, Complex.ofReal_mul] using this
    have hsum_y_sq : ∑ p : ι, y p ^ 2 = Complex.exp (2 * Complex.I * (φ γ : ℂ)) := by
      calc ∑ p : ι, y p ^ 2
          = dotProduct y y := by simp [dotProduct, sq]
        _ = dotProduct (V.mulVec vC) (V.mulVec vC) := rfl
        _ = dotProduct (Matrix.vecMul vC Vᵀ) (V.mulVec vC) := by rw [← Matrix.vecMul_transpose]
        _ = dotProduct vC (Vᵀ.mulVec (V.mulVec vC)) :=
            (Matrix.dotProduct_mulVec vC Vᵀ (V.mulVec vC)).symm
        _ = dotProduct vC (K.mulVec vC) := by rw [Matrix.mulVec_mulVec]
        _ = dotProduct vC ((⟨α γ, β γ⟩ : ℂ) • vC) := by rw [hKvC]
        _ = (⟨α γ, β γ⟩ : ℂ) * ∑ r : ι, vC r * vC r := by
            simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => by ring
        _ = Complex.exp (2 * Complex.I * (φ γ : ℂ)) := by rw [hsum_vC, mul_one, hφ_exp γ]
    have hsum_w_sq : ∑ p : ι, w p ^ 2 = 1 := by
      have hexp : Complex.exp (2 * Complex.I * (φ γ : ℂ)) *
          Complex.exp (-(Complex.I * (φ γ : ℂ))) ^ 2 = 1 := by
        rw [sq, ← Complex.exp_add, ← Complex.exp_add]
        have : 2 * Complex.I * (φ γ : ℂ) + (-(Complex.I * (φ γ : ℂ)) + -(Complex.I * (φ γ : ℂ))) = 0 := by
          ring
        rw [this, Complex.exp_zero]
      calc ∑ p : ι, w p ^ 2
          = (∑ p : ι, y p ^ 2) * Complex.exp (-(Complex.I * (φ γ : ℂ))) ^ 2 := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ => by dsimp [w]; ring
        _ = 1 := by rw [hsum_y_sq, hexp]
    have hsum_w_norm : ∑ p : ι, ‖w p‖ ^ 2 = 1 := by
      have hexp_norm : ‖Complex.exp (-(Complex.I * (φ γ : ℂ)))‖ = 1 := by
        have : -(Complex.I * (φ γ : ℂ)) = ((-φ γ : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this]; exact Complex.norm_exp_ofReal_mul_I (-φ γ)
      have hnorm_y : ∑ p : ι, star (y p) * y p = 1 := by
        have hstar_y : ∀ p, star (y p) = ∑ r, star (V p r) * vC r := fun p => by
          simp only [y, Matrix.mulVec, dotProduct, star_sum, star_mul', vC, Complex.star_def,
            Complex.conj_ofReal]
        calc ∑ p : ι, star (y p) * y p
            = ∑ p, (∑ r, star (V p r) * vC r) * ∑ s, V p s * vC s :=
              Finset.sum_congr rfl fun p _ => by rw [hstar_y p]; rfl
          _ = ∑ r, vC r * ∑ s, (∑ p, star (V p r) * V p s) * vC s := by
              have hL : (∑ p, (∑ r, star (V p r) * vC r) * ∑ s, V p s * vC s) =
                  ∑ r, ∑ s, ∑ p, star (V p r) * vC r * (V p s * vC s) := by
                simp_rw [Finset.sum_mul, Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun r _ => ?_
                rw [Finset.sum_comm]
              rw [hL]
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun s _ => ?_
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun p _ => by ring
          _ = ∑ r, vC r * vC r := by
              refine Finset.sum_congr rfl fun r _ => ?_
              have hinner : ∀ s, ∑ p, star (V p r) * V p s = if r = s then 1 else 0 := by
                intro s
                have h := congrFun (congrFun hV_unit r) s
                simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
              simp_rw [hinner]
              rw [Finset.sum_eq_single r]
              · simp
              · intro s _ hsr; simp [Ne.symm hsr]
              · intro h; exact (h (Finset.mem_univ _)).elim
          _ = 1 := hsum_vC
      have hc : ((∑ p : ι, ‖w p‖ ^ 2 : ℝ) : ℂ) = 1 := by
        rw [Complex.ofReal_sum, ← hnorm_y]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [show ‖w p‖ = ‖y p‖ by simp [w, hexp_norm], ← complex_star_mul_eq_norm_sq]
      exact Complex.ofReal_injective (by simpa using hc)
    have hsum_im_sq : ∑ p : ι, 2 * (w p).im ^ 2 = 0 := by
      have hre_sq : ∑ p : ι, (w p ^ 2).re = 1 := by
        rw [← Complex.re_sum, hsum_w_sq, Complex.one_re]
      have hident : ∀ z : ℂ, 2 * z.im ^ 2 = ‖z‖ ^ 2 - (z ^ 2).re := fun z => by
        rw [norm_sq_eq_re_sq_add_im_sq, show z ^ 2 = z * z from sq z, Complex.mul_re]
        ring
      simp_rw [hident (w _), Finset.sum_sub_distrib, hsum_w_norm, hre_sq, sub_self]
    have him0 : 2 * (w (a, b)).im ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun p _ => by positivity)).mp hsum_im_sq (a, b)
        (Finset.mem_univ _)
    have hw_im : (w (a, b)).im = 0 := by nlinarith [sq_nonneg (w (a, b)).im]
    simpa [w, hy_entry (a, b)] using hw_im

/-- Strict gap inequality for `p < 2`: for every zero-free nonflat unitary `U ∈ U(n)`,
`∑_{a,b} ‖U_{ab}‖^(p-2) - n * E_p(U) > 0`. -/
theorem strict_gap_pos_of_lt_two {n : ℕ} {p : ℝ} (hp2 : p < 2)
    {U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hnz : ∀ a b, U a b ≠ 0) (hnonflat : ¬ IsFlat U) :
    0 < (∑ a : Fin n, ∑ b : Fin n, ‖U a b‖ ^ (p - 2)) - (n : ℝ) * entryEnergy p U := by
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    exact hnonflat fun i => Fin.elim0 i
  have hn_rpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  let ι := Fin n × Fin n
  let r : ι → ℝ := fun x => ‖U x.1 x.2‖
  have hr_pos : ∀ x : ι, 0 < r x := fun x => norm_pos_iff.mpr (hnz x.1 x.2)
  have hsum_r2 : ∑ x : ι, r x ^ 2 = n := by
    have h := hsNormSq_unitary hU
    simpa [ι, hsNormSq, r, Fintype.sum_prod_type] using h
  have hex_neq : ∃ x y : ι, r x ≠ r y := by
    by_contra hall
    push Not at hall
    apply hnonflat
    let x₀ : ι := (⟨0, hn_pos⟩, ⟨0, hn_pos⟩)
    have hconst : ∀ x : ι, r x = r x₀ := fun x => hall x x₀
    have hsq_eq : (n : ℝ) * (n : ℝ) * r x₀ ^ 2 = n := by
      calc (n : ℝ) * (n : ℝ) * r x₀ ^ 2
          = ∑ _x : ι, r x₀ ^ 2 := by
            simp [ι, Fintype.card_prod, mul_assoc]
        _ = ∑ x : ι, r x ^ 2 := Finset.sum_congr rfl fun x _ => by rw [hconst x]
        _ = n := hsum_r2
    have hr0_sq : r x₀ ^ 2 = (n : ℝ)⁻¹ := by
      have : (n : ℝ) * r x₀ ^ 2 = 1 := by
        apply mul_left_cancel₀ (ne_of_gt hn_rpos)
        linarith
      field_simp [ne_of_gt hn_rpos]
      linarith
    rw [isFlat_iff_norm_sq]
    intro a b
    simpa [r, hconst (a, b)] using hr0_sq
  have hdouble_neg :
      ∑ x : ι, ∑ y : ι, (r x ^ 2 - r y ^ 2) * (r x ^ (p - 2) - r y ^ (p - 2)) < 0 := by
    have hle : ∀ x y : ι, (r x ^ 2 - r y ^ 2) * (r x ^ (p - 2) - r y ^ (p - 2)) ≤ 0 := by
      intro x y
      rcases lt_trichotomy (r x) (r y) with hlt | heq | hgt
      · have h1 : r x ^ 2 < r y ^ 2 := sq_lt_sq' (by linarith [hr_pos x, hr_pos y]) hlt
        have h2 : r y ^ (p - 2) < r x ^ (p - 2) :=
          Real.rpow_lt_rpow_of_neg (hr_pos x) hlt (by linarith)
        nlinarith
      · rw [heq]; simp
      · have h1 : r y ^ 2 < r x ^ 2 := sq_lt_sq' (by linarith [hr_pos x, hr_pos y]) hgt
        have h2 : r x ^ (p - 2) < r y ^ (p - 2) :=
          Real.rpow_lt_rpow_of_neg (hr_pos y) hgt (by linarith)
        nlinarith
    rcases hex_neq with ⟨x₀, y₀, hne⟩
    have hlt_xy : (r x₀ ^ 2 - r y₀ ^ 2) * (r x₀ ^ (p - 2) - r y₀ ^ (p - 2)) < 0 := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : r x₀ ^ 2 < r y₀ ^ 2 := sq_lt_sq' (by linarith [hr_pos x₀, hr_pos y₀]) hlt
        have h2 : r y₀ ^ (p - 2) < r x₀ ^ (p - 2) :=
          Real.rpow_lt_rpow_of_neg (hr_pos x₀) hlt (by linarith)
        nlinarith
      · have h1 : r y₀ ^ 2 < r x₀ ^ 2 := sq_lt_sq' (by linarith [hr_pos x₀, hr_pos y₀]) hgt
        have h2 : r x₀ ^ (p - 2) < r y₀ ^ (p - 2) :=
          Real.rpow_lt_rpow_of_neg (hr_pos y₀) hgt (by linarith)
        nlinarith
    have hpos_neg :
        0 < ∑ x : ι, ∑ y : ι, -((r x ^ 2 - r y ^ 2) * (r x ^ (p - 2) - r y ^ (p - 2))) :=
      Finset.sum_pos' (fun x _ => Finset.sum_nonneg fun y _ => neg_nonneg.mpr (hle x y))
        ⟨x₀, Finset.mem_univ _,
          Finset.sum_pos' (fun y _ => neg_nonneg.mpr (hle x₀ y))
            ⟨y₀, Finset.mem_univ _, neg_pos.mpr hlt_xy⟩⟩
    simp only [Finset.sum_neg_distrib] at hpos_neg
    linarith
  have hident :
      ∑ x : ι, ∑ y : ι, (r x ^ 2 - r y ^ 2) * (r x ^ (p - 2) - r y ^ (p - 2)) =
        -2 * (n : ℝ) * ((∑ x : ι, r x ^ (p - 2)) - (n : ℝ) * ∑ x : ι, r x ^ p) := by
    have hprod : ∀ x : ι, r x ^ 2 * r x ^ (p - 2) = r x ^ p := fun x => by
      rw [← Real.rpow_two (r x), ← Real.rpow_add (hr_pos x)]
      congr 1; ring
    have hexpand : ∀ x y : ι,
        (r x ^ 2 - r y ^ 2) * (r x ^ (p - 2) - r y ^ (p - 2)) =
          r x ^ p + r y ^ p - r x ^ 2 * r y ^ (p - 2) - r y ^ 2 * r x ^ (p - 2) := fun x y => by
      calc (r x ^ 2 - r y ^ 2) * (r x ^ (p - 2) - r y ^ (p - 2))
          = r x ^ 2 * r x ^ (p - 2) + r y ^ 2 * r y ^ (p - 2) -
              r x ^ 2 * r y ^ (p - 2) - r y ^ 2 * r x ^ (p - 2) := by ring
        _ = _ := by rw [hprod x, hprod y]
    simp_rw [hexpand, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : ∑ x : ι, ∑ _y : ι, r x ^ p = (n : ℝ) ^ 2 * ∑ x : ι, r x ^ p := by
      simp only [ι, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul, ← sq, Nat.cast_pow, ← Finset.mul_sum]
    have h2 : ∑ _x : ι, ∑ y : ι, r y ^ p = (n : ℝ) ^ 2 * ∑ y : ι, r y ^ p := by
      simp only [ι, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul, ← sq, Nat.cast_pow]
    have h3 : ∑ x : ι, ∑ y : ι, r x ^ 2 * r y ^ (p - 2) = (n : ℝ) * ∑ y : ι, r y ^ (p - 2) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hsum_r2]
    have h4 : ∑ x : ι, ∑ y : ι, r y ^ 2 * r x ^ (p - 2) = (n : ℝ) * ∑ x : ι, r x ^ (p - 2) := by
      simp_rw [← Finset.sum_mul]
      rw [hsum_r2, Finset.mul_sum]
    rw [h1, h2, h3, h4]
    ring
  rw [hident] at hdouble_neg
  have hgap : 0 < (∑ x : ι, r x ^ (p - 2)) - (n : ℝ) * ∑ x : ι, r x ^ p := by nlinarith
  simpa [ι, entryEnergy, r, Fintype.sum_prod_type] using hgap

/-- Strict gap inequality for `p > 2`: for every nonflat unitary `U ∈ U(n)` (even with zeros),
`∑_{a,b} ‖U_{ab}‖^(p-2) - n * E_p(U) < 0`. -/
theorem strict_gap_neg_of_two_lt {n : ℕ} {p : ℝ} (hp2 : 2 < p)
    {U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hnonflat : ¬ IsFlat U) :
    (∑ a : Fin n, ∑ b : Fin n, ‖U a b‖ ^ (p - 2)) - (n : ℝ) * entryEnergy p U < 0 := by
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    exact hnonflat fun i => Fin.elim0 i
  have hn_rpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  let ι := Fin n × Fin n
  let r : ι → ℝ := fun x => ‖U x.1 x.2‖
  have hr_nn : ∀ x : ι, 0 ≤ r x := fun x => norm_nonneg _
  have hsum_r2 : ∑ x : ι, r x ^ 2 = n := by
    have h := hsNormSq_unitary hU
    simpa [ι, hsNormSq, r, Fintype.sum_prod_type] using h
  have hex_neq : ∃ x y : ι, r x ≠ r y := by
    by_contra hall
    push Not at hall
    apply hnonflat
    let x₀ : ι := (⟨0, hn_pos⟩, ⟨0, hn_pos⟩)
    have hconst : ∀ x : ι, r x = r x₀ := fun x => hall x x₀
    have hsq_eq : (n : ℝ) * (n : ℝ) * r x₀ ^ 2 = n := by
      calc (n : ℝ) * (n : ℝ) * r x₀ ^ 2
          = ∑ _x : ι, r x₀ ^ 2 := by simp [ι, Fintype.card_prod, mul_assoc]
        _ = ∑ x : ι, r x ^ 2 := Finset.sum_congr rfl fun x _ => by rw [hconst x]
        _ = n := hsum_r2
    have hr0_sq : r x₀ ^ 2 = (n : ℝ)⁻¹ := by
      have : (n : ℝ) * r x₀ ^ 2 = 1 := by
        apply mul_left_cancel₀ (ne_of_gt hn_rpos)
        linarith
      field_simp [ne_of_gt hn_rpos]
      linarith
    rw [isFlat_iff_norm_sq]
    intro a b
    simpa [r, hconst (a, b)] using hr0_sq
  have hdouble_pos :
      0 < ∑ x : ι, ∑ y : ι, (r x ^ 2 - r y ^ 2) * (r x ^ (p - 2) - r y ^ (p - 2)) := by
    have hge : ∀ x y : ι, 0 ≤ (r x ^ 2 - r y ^ 2) * (r x ^ (p - 2) - r y ^ (p - 2)) := by
      intro x y
      rcases lt_trichotomy (r x) (r y) with hlt | heq | hgt
      · have h1 : r x ^ 2 < r y ^ 2 := sq_lt_sq' (by linarith [hr_nn x, hr_nn y]) hlt
        have h2 : r x ^ (p - 2) < r y ^ (p - 2) :=
          Real.rpow_lt_rpow (hr_nn x) hlt (by linarith)
        nlinarith
      · rw [heq]; simp
      · have h1 : r y ^ 2 < r x ^ 2 := sq_lt_sq' (by linarith [hr_nn x, hr_nn y]) hgt
        have h2 : r y ^ (p - 2) < r x ^ (p - 2) :=
          Real.rpow_lt_rpow (hr_nn y) hgt (by linarith)
        nlinarith
    rcases hex_neq with ⟨x₀, y₀, hne⟩
    have hgt_xy : 0 < (r x₀ ^ 2 - r y₀ ^ 2) * (r x₀ ^ (p - 2) - r y₀ ^ (p - 2)) := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : r x₀ ^ 2 < r y₀ ^ 2 := sq_lt_sq' (by linarith [hr_nn x₀, hr_nn y₀]) hlt
        have h2 : r x₀ ^ (p - 2) < r y₀ ^ (p - 2) :=
          Real.rpow_lt_rpow (hr_nn x₀) hlt (by linarith)
        nlinarith
      · have h1 : r y₀ ^ 2 < r x₀ ^ 2 := sq_lt_sq' (by linarith [hr_nn x₀, hr_nn y₀]) hgt
        have h2 : r y₀ ^ (p - 2) < r x₀ ^ (p - 2) :=
          Real.rpow_lt_rpow (hr_nn y₀) hgt (by linarith)
        nlinarith
    refine Finset.sum_pos' (fun x _ => Finset.sum_nonneg fun y _ => hge x y)
      ⟨x₀, Finset.mem_univ _,
        Finset.sum_pos' (fun y _ => hge x₀ y) ⟨y₀, Finset.mem_univ _, hgt_xy⟩⟩
  have hident :
      ∑ x : ι, ∑ y : ι, (r x ^ 2 - r y ^ 2) * (r x ^ (p - 2) - r y ^ (p - 2)) =
        -2 * (n : ℝ) * ((∑ x : ι, r x ^ (p - 2)) - (n : ℝ) * ∑ x : ι, r x ^ p) := by
    have hprod : ∀ x : ι, r x ^ 2 * r x ^ (p - 2) = r x ^ p := fun x => by
      rcases eq_or_lt_of_le (hr_nn x) with h0 | hpos
      · rw [← h0, zero_pow (by norm_num), zero_mul, Real.zero_rpow (by linarith)]
      · rw [← Real.rpow_two (r x), ← Real.rpow_add hpos]
        congr 1; ring
    have hexpand : ∀ x y : ι,
        (r x ^ 2 - r y ^ 2) * (r x ^ (p - 2) - r y ^ (p - 2)) =
          r x ^ p + r y ^ p - r x ^ 2 * r y ^ (p - 2) - r y ^ 2 * r x ^ (p - 2) := fun x y => by
      calc (r x ^ 2 - r y ^ 2) * (r x ^ (p - 2) - r y ^ (p - 2))
          = r x ^ 2 * r x ^ (p - 2) + r y ^ 2 * r y ^ (p - 2) -
              r x ^ 2 * r y ^ (p - 2) - r y ^ 2 * r x ^ (p - 2) := by ring
        _ = _ := by rw [hprod x, hprod y]
    simp_rw [hexpand, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : ∑ x : ι, ∑ _y : ι, r x ^ p = (n : ℝ) ^ 2 * ∑ x : ι, r x ^ p := by
      simp only [ι, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul, ← sq, Nat.cast_pow, ← Finset.mul_sum]
    have h2 : ∑ _x : ι, ∑ y : ι, r y ^ p = (n : ℝ) ^ 2 * ∑ y : ι, r y ^ p := by
      simp only [ι, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul, ← sq, Nat.cast_pow]
    have h3 : ∑ x : ι, ∑ y : ι, r x ^ 2 * r y ^ (p - 2) = (n : ℝ) * ∑ y : ι, r y ^ (p - 2) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hsum_r2]
    have h4 : ∑ x : ι, ∑ y : ι, r y ^ 2 * r x ^ (p - 2) = (n : ℝ) * ∑ x : ι, r x ^ (p - 2) := by
      simp_rw [← Finset.sum_mul]
      rw [hsum_r2, Finset.mul_sum]
    rw [h1, h2, h3, h4]
    ring
  rw [hident] at hdouble_pos
  have hgap : (∑ x : ι, r x ^ (p - 2)) - (n : ℝ) * ∑ x : ι, r x ^ p < 0 := by nlinarith
  simpa [ι, entryEnergy, r, Fintype.sum_prod_type] using hgap

/-- Exact sum of `normalizedCurvature p (θ γ) U (C γ)` over a Takagi basis `{C_γ}` with phases
`φ_γ`, expressed directly in terms of `sin (θ γ + φ γ)`. -/
theorem sum_normalizedCurvature_takagi_eq {n : ℕ} {p : ℝ}
    {U : Matrix (Fin n) (Fin n) ℂ}
    {C : Fin n × Fin n → Matrix (Fin n) (Fin n) ℂ} {φ θ : Fin n × Fin n → ℝ}
    (hvalid : (∀ a b, U a b ≠ 0) ∨ 2 < p)
    (hcomp1 : ∀ a b, ∑ γ, ‖(U * C γ) a b‖ ^ 2 = 1)
    (hcomp2 : ∑ γ, C γ * C γ = (n : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))
    (halign : ∀ γ a b,
      ((U * C γ) a b * star (unitPhase U a b) * Complex.exp (-(Complex.I * (φ γ : ℂ)))).im = 0) :
    ∑ γ, normalizedCurvature p (θ γ) U (C γ) =
      (∑ a : Fin n, ∑ b : Fin n, ‖U a b‖ ^ (p - 2) *
          (1 + (p - 2) * ∑ γ, ‖(U * C γ) a b‖ ^ 2 * Real.sin (θ γ + φ γ) ^ 2)) -
      (n : ℝ) * entryEnergy p U := by
  have him_eq : ∀ γ a b, U a b ≠ 0 →
      (Complex.exp (Complex.I * (θ γ : ℂ)) * (U * C γ) a b * star (entryPhase U a b)).im ^ 2 =
        ‖(U * C γ) a b‖ ^ 2 * Real.sin (θ γ + φ γ) ^ 2 := by
    intro γ a b hUab
    let z := (U * C γ) a b * star (unitPhase U a b) * Complex.exp (-(Complex.I * (φ γ : ℂ)))
    have hz_im : z.im = 0 := halign γ a b
    have hz_eq : z = (z.re : ℂ) := Complex.ext rfl (by simpa using hz_im)
    have hnorm_z : z.re ^ 2 = ‖(U * C γ) a b‖ ^ 2 := by
      have hexp : ‖Complex.exp (-(Complex.I * (φ γ : ℂ)))‖ = 1 := by
        have : -(Complex.I * (φ γ : ℂ)) = ((-φ γ : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this]; exact Complex.norm_exp_ofReal_mul_I (-φ γ)
      have hnz : ‖z‖ = ‖(U * C γ) a b‖ := by
        simp only [z, norm_mul, norm_star, norm_unitPhase, hexp, mul_one]
      have hsq := norm_sq_eq_re_sq_add_im_sq z
      rw [hnz, halign γ a b] at hsq
      linarith
    have hprod :
        Complex.exp (Complex.I * (θ γ : ℂ)) * (U * C γ) a b * star (entryPhase U a b) =
          (z.re : ℂ) * Complex.exp (((θ γ + φ γ : ℝ) : ℂ) * Complex.I) := by
      rw [← unitPhase_eq_entryPhase_of_ne_zero hUab]
      have hexp : Complex.exp (-(Complex.I * (φ γ : ℂ))) *
          Complex.exp (((θ γ + φ γ : ℝ) : ℂ) * Complex.I) =
          Complex.exp (Complex.I * (θ γ : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1; push_cast; ring
      calc Complex.exp (Complex.I * (θ γ : ℂ)) * (U * C γ) a b * star (unitPhase U a b)
          = (Complex.exp (-(Complex.I * (φ γ : ℂ))) *
              Complex.exp (((θ γ + φ γ : ℝ) : ℂ) * Complex.I)) *
              ((U * C γ) a b * star (unitPhase U a b)) := by rw [hexp]; ring
        _ = z * Complex.exp (((θ γ + φ γ : ℝ) : ℂ) * Complex.I) := by simp only [z]; ring
        _ = (z.re : ℂ) * Complex.exp (((θ γ + φ γ : ℝ) : ℂ) * Complex.I) :=
            congrArg (· * Complex.exp (((θ γ + φ γ : ℝ) : ℂ) * Complex.I)) hz_eq
    rw [hprod, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, mul_pow, hnorm_z]
  unfold normalizedCurvature
  rw [Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hUab : U a b = 0
    · rcases hvalid with hnz | hp2
      · exact (hnz a b hUab).elim
      · simp [hUab, Real.zero_rpow (by linarith : p - 2 ≠ 0)]
    · calc ∑ γ, ‖U a b‖ ^ (p - 2) *
              (‖(U * C γ) a b‖ ^ 2 +
                (p - 2) * (Complex.exp (Complex.I * (θ γ : ℂ)) * (U * C γ) a b *
                  star (entryPhase U a b)).im ^ 2)
          = ‖U a b‖ ^ (p - 2) *
              ((∑ γ, ‖(U * C γ) a b‖ ^ 2) +
                (p - 2) * ∑ γ, ‖(U * C γ) a b‖ ^ 2 * Real.sin (θ γ + φ γ) ^ 2) := by
            rw [← Finset.mul_sum]
            congr 1
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            congr 2
            refine Finset.sum_congr rfl fun γ _ => him_eq γ a b hUab
        _ = ‖U a b‖ ^ (p - 2) *
              (1 + (p - 2) * ∑ γ, ‖(U * C γ) a b‖ ^ 2 * Real.sin (θ γ + φ γ) ^ 2) := by
            rw [hcomp1 a b]
  · rw [Finset.sum_comm]
    unfold entryEnergy
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hsum_acc :
        ∑ γ, ‖U a b‖ ^ (p - 2) * (star (U a b) * (U * (C γ * C γ)) a b).re =
          ‖U a b‖ ^ (p - 2) * (star (U a b) * (U * ∑ γ, C γ * C γ) a b).re := by
      rw [← Finset.mul_sum]
      congr 1
      rw [Matrix.mul_sum, Matrix.sum_apply, Finset.mul_sum, Complex.re_sum]
    rw [hsum_acc, hcomp2, Matrix.mul_smul, mul_one, Matrix.smul_apply, smul_eq_mul]
    have hre : (star (U a b) * ((n : ℂ) * U a b)).re = (n : ℝ) * ‖U a b‖ ^ 2 := by
      calc (star (U a b) * ((n : ℂ) * U a b)).re
          = ((n : ℂ) * (star (U a b) * U a b)).re := by congr 1; ring
        _ = ((n : ℝ) * ‖U a b‖ ^ 2 : ℝ) := by
            rw [complex_star_mul_eq_norm_sq, show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast,
              ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hre]
    by_cases hUab : U a b = 0
    · rcases hvalid with hnz | hp2
      · exact (hnz a b hUab).elim
      · simp [hUab, Real.zero_rpow (by linarith : p - 2 ≠ 0),
          Real.zero_rpow (by linarith : p ≠ 0)]
    · have hpow : ‖U a b‖ ^ (p - 2) * ‖U a b‖ ^ 2 = ‖U a b‖ ^ p := by
        rw [← Real.rpow_two ‖U a b‖, ← Real.rpow_add (norm_pos_iff.mpr hUab)]
        congr 1; ring
      calc ‖U a b‖ ^ (p - 2) * ((n : ℝ) * ‖U a b‖ ^ 2)
          = (n : ℝ) * (‖U a b‖ ^ (p - 2) * ‖U a b‖ ^ 2) := by ring
        _ = (n : ℝ) * ‖U a b‖ ^ p := by rw [hpow]

/-- Perturbed lower bound for `0 < p < 2`: when every `|sin (θ γ + φ γ)| ≤ s`, the sum of
`normalizedCurvature p (θ γ) U (C γ)` is at least
`(1 + (p - 2) * s^2) * ∑ ‖U_{ab}‖^(p-2) - n * E_p(U)`. -/
theorem sum_normalizedCurvature_takagi_ge_of_lt_two {n : ℕ} {p s : ℝ} (hp2 : p < 2)
    {U : Matrix (Fin n) (Fin n) ℂ}
    {C : Fin n × Fin n → Matrix (Fin n) (Fin n) ℂ} {φ θ : Fin n × Fin n → ℝ}
    (hnz : ∀ a b, U a b ≠ 0)
    (hcomp1 : ∀ a b, ∑ γ, ‖(U * C γ) a b‖ ^ 2 = 1)
    (hcomp2 : ∑ γ, C γ * C γ = (n : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))
    (halign : ∀ γ a b,
      ((U * C γ) a b * star (unitPhase U a b) * Complex.exp (-(Complex.I * (φ γ : ℂ)))).im = 0)
    (hsin : ∀ γ, Real.sin (θ γ + φ γ) ^ 2 ≤ s ^ 2) :
    (1 + (p - 2) * s ^ 2) * (∑ a : Fin n, ∑ b : Fin n, ‖U a b‖ ^ (p - 2)) -
        (n : ℝ) * entryEnergy p U ≤
      ∑ γ, normalizedCurvature p (θ γ) U (C γ) := by
  rw [sum_normalizedCurvature_takagi_eq (Or.inl hnz) hcomp1 hcomp2 halign]
  apply sub_le_sub_right
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [mul_comm (1 + (p - 2) * s ^ 2)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (norm_nonneg _) _)
  have hsum_le : ∑ γ, ‖(U * C γ) a b‖ ^ 2 * Real.sin (θ γ + φ γ) ^ 2 ≤ s ^ 2 := by
    calc ∑ γ, ‖(U * C γ) a b‖ ^ 2 * Real.sin (θ γ + φ γ) ^ 2
        ≤ ∑ γ, ‖(U * C γ) a b‖ ^ 2 * s ^ 2 :=
          Finset.sum_le_sum fun γ _ => mul_le_mul_of_nonneg_left (hsin γ) (sq_nonneg _)
      _ = (∑ γ, ‖(U * C γ) a b‖ ^ 2) * s ^ 2 := (Finset.sum_mul _ _ _).symm
      _ = s ^ 2 := by rw [hcomp1 a b, one_mul]
  nlinarith

/-- Perturbed upper bound for `p > 2`: when every `sin (θ γ + φ γ) ^ 2 ≤ s ^ 2`, the sum of
`normalizedCurvature p (θ γ) U (C γ)` is at most
`(1 + (p - 2) * s^2) * ∑ ‖U_{ab}‖^(p-2) - n * E_p(U)`. -/
theorem sum_normalizedCurvature_takagi_le_of_two_lt {n : ℕ} {p s : ℝ} (hp2 : 2 < p)
    {U : Matrix (Fin n) (Fin n) ℂ}
    {C : Fin n × Fin n → Matrix (Fin n) (Fin n) ℂ} {φ θ : Fin n × Fin n → ℝ}
    (hcomp1 : ∀ a b, ∑ γ, ‖(U * C γ) a b‖ ^ 2 = 1)
    (hcomp2 : ∑ γ, C γ * C γ = (n : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))
    (halign : ∀ γ a b,
      ((U * C γ) a b * star (unitPhase U a b) * Complex.exp (-(Complex.I * (φ γ : ℂ)))).im = 0)
    (hsin : ∀ γ, Real.sin (θ γ + φ γ) ^ 2 ≤ s ^ 2) :
    ∑ γ, normalizedCurvature p (θ γ) U (C γ) ≤
      (1 + (p - 2) * s ^ 2) * (∑ a : Fin n, ∑ b : Fin n, ‖U a b‖ ^ (p - 2)) -
        (n : ℝ) * entryEnergy p U := by
  rw [sum_normalizedCurvature_takagi_eq (Or.inr hp2) hcomp1 hcomp2 halign]
  apply sub_le_sub_right
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [mul_comm (1 + (p - 2) * s ^ 2)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (norm_nonneg _) _)
  have hsum_le : ∑ γ, ‖(U * C γ) a b‖ ^ 2 * Real.sin (θ γ + φ γ) ^ 2 ≤ s ^ 2 := by
    calc ∑ γ, ‖(U * C γ) a b‖ ^ 2 * Real.sin (θ γ + φ γ) ^ 2
        ≤ ∑ γ, ‖(U * C γ) a b‖ ^ 2 * s ^ 2 :=
          Finset.sum_le_sum fun γ _ => mul_le_mul_of_nonneg_left (hsin γ) (sq_nonneg _)
      _ = (∑ γ, ‖(U * C γ) a b‖ ^ 2) * s ^ 2 := (Finset.sum_mul _ _ _).symm
      _ = s ^ 2 := by rw [hcomp1 a b, one_mul]
  nlinarith

/-- Universal order-four amplification for `0 < p < 2` (including `p = 1`):
for every nonflat unitary `U ∈ U(n)`, there exists `z` with `‖z‖ = 1` such that `U ⊗ hadamard4 z`
is not a local maximizer of `E_p` on `U(4n)`. -/
theorem nonflat_exists_hadamard4_not_isLocalMax {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp2 : p < 2)
    {U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hnonflat : ¬ IsFlat U) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ¬ IsLocalMaxOnUnitary p (U ⊗ₖ hadamard4 z) := by
  by_cases hzero : ∃ a b, U a b = 0
  · refine ⟨1, by simp, ?_⟩
    have hH1 : hadamard4 1 ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ :=
      hadamard4_mem_unitaryGroup (by simp)
    rcases hzero with ⟨a, b, hab⟩
    exact not_isLocalMaxOnUnitary_of_exists_zero hp0 hp2 (kronecker_mem_unitaryGroup hU hH1)
      ⟨(a, (0, 0)), (b, (0, 0)), by simp [hab]⟩
  · push Not at hzero
    rcases exists_takagi_hermitianBasis hU with ⟨C, φ, hCherm, hcomp1, hcomp2, halign⟩
    have hsum_pos : 0 < ∑ γ, normalizedCurvature p (-φ γ) U (C γ) := by
      have hge := sum_normalizedCurvature_takagi_ge_of_lt_two hp2 hzero hcomp1 hcomp2 halign
        (s := 0) (θ := fun γ => -φ γ) (fun γ => by simp)
      simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero, one_mul] at hge
      have hgap := strict_gap_pos_of_lt_two hp2 hU hzero hnonflat
      linarith
    have hex : ∃ γ, 0 < normalizedCurvature p (-φ γ) U (C γ) := by
      by_contra hall
      push Not at hall
      have := Finset.sum_nonpos fun γ (_ : γ ∈ Finset.univ) => hall γ
      linarith
    rcases hex with ⟨γ, hQpos⟩
    let θ := -φ γ
    let z := Complex.exp (-(2 * Complex.I * (θ : ℂ)))
    have hz : ‖z‖ = 1 := by
      have : -(2 * Complex.I * (θ : ℂ)) = ((-2 * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      simp only [z, this]; exact Complex.norm_exp_ofReal_mul_I (-2 * θ)
    have hHz_unit := hadamard4_mem_unitaryGroup hz
    have hHz_flat := hadamard4_isFlat hz
    rcases hadamard4_realizesPhase θ with ⟨D, hDherm, hDne, hDphase⟩
    refine ⟨z, hz, ?_⟩
    have hcurv : 0 < entryEnergyCurvature p (U ⊗ₖ hadamard4 z) (C γ ⊗ₖ D) := by
      rw [entryEnergyCurvature_kronecker_of_phase p θ hHz_unit hHz_flat hDherm hDphase]
      have h1 : 0 < (Fintype.card (Fin 2 × Fin 2) : ℝ) ^ (1 - p / 2) :=
        Real.rpow_pos_of_pos (by norm_num) _
      have h2 : 0 < hsNormSq D := (hsNormSq_pos_iff D).mpr hDne
      positivity
    have hvalid : ∀ x y, (U ⊗ₖ hadamard4 z) x y ≠ 0 := fun x y => by
      simp [hzero x.1 y.1, hHz_flat.ne_zero x.2 y.2]
    exact not_isLocalMaxOnUnitary_of_curvature_pos hp0 (isHermitian_kronecker (hCherm γ) hDherm)
      (Or.inl hvalid) hcurv

/-- Universal order-four amplification for `p > 2`:
for every nonflat unitary `U ∈ U(n)`, there exists `z` with `‖z‖ = 1` such that `U ⊗ hadamard4 z`
is not a local minimizer of `E_p` on `U(4n)`. -/
theorem nonflat_exists_hadamard4_not_isLocalMin {n : ℕ} {p : ℝ} (hp2 : 2 < p)
    {U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hnonflat : ¬ IsFlat U) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ¬ IsLocalMinOnUnitary p (U ⊗ₖ hadamard4 z) := by
  rcases exists_takagi_hermitianBasis hU with ⟨C, φ, hCherm, hcomp1, hcomp2, halign⟩
  have hsum_neg : ∑ γ, normalizedCurvature p (-φ γ) U (C γ) < 0 := by
    have hle := sum_normalizedCurvature_takagi_le_of_two_lt hp2 hcomp1 hcomp2 halign
      (s := 0) (θ := fun γ => -φ γ) (fun γ => by simp)
    simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero, one_mul] at hle
    have hgap := strict_gap_neg_of_two_lt hp2 hU hnonflat
    linarith
  have hex : ∃ γ, normalizedCurvature p (-φ γ) U (C γ) < 0 := by
    by_contra hall
    push Not at hall
    have := Finset.sum_nonneg fun γ (_ : γ ∈ Finset.univ) => hall γ
    linarith
  rcases hex with ⟨γ, hQneg⟩
  let θ := -φ γ
  let z := Complex.exp (-(2 * Complex.I * (θ : ℂ)))
  have hz : ‖z‖ = 1 := by
    have : -(2 * Complex.I * (θ : ℂ)) = ((-2 * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    simp only [z, this]; exact Complex.norm_exp_ofReal_mul_I (-2 * θ)
  have hHz_unit := hadamard4_mem_unitaryGroup hz
  have hHz_flat := hadamard4_isFlat hz
  rcases hadamard4_realizesPhase θ with ⟨D, hDherm, hDne, hDphase⟩
  refine ⟨z, hz, ?_⟩
  have hcurv : entryEnergyCurvature p (U ⊗ₖ hadamard4 z) (C γ ⊗ₖ D) < 0 := by
    rw [entryEnergyCurvature_kronecker_of_phase p θ hHz_unit hHz_flat hDherm hDphase]
    have h1 : 0 < (Fintype.card (Fin 2 × Fin 2) : ℝ) ^ (1 - p / 2) :=
      Real.rpow_pos_of_pos (by norm_num) _
    have h2 : 0 < hsNormSq D := (hsNormSq_pos_iff D).mpr hDne
    exact mul_neg_of_pos_of_neg (mul_pos h1 h2) hQneg
  exact not_isLocalMinOnUnitary_of_curvature_neg (by linarith : 0 < p)
    (isHermitian_kronecker (hCherm γ) hDherm) (Or.inr hp2) hcurv

end TakagiGap

end TruthMines.AlmostHadamardAmplification
