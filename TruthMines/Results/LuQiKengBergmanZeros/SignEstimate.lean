module

public import TruthMines.Results.LuQiKengBergmanZeros.Perturbation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Convex.Deriv

/-!
# Explicit Polar Comparison and 96-Cell Interval Enclosure for Negative Kernel Sign

This module proves that for all `0 < e ≤ 2⁻¹ ^ 256`,
`(weightedKernel (fiberRadius (3 / 4) e) ((1 - e ^ 2 : ℝ) : ℂ) (-((1 - e ^ 2 : ℝ) : ℂ))).re < 0`,
implementing the explicit finite-`e` polar comparison (Prop. 4.2 and the `e ≤ 2⁻²⁵⁶` bound of
Prop. 4.5 in `papers/lu-qi-keng-bergman-kernel-zeros/main.tex`) paired with an independent
96-cell pure-integer interval enclosure certifying `I(3/4) < -1/500`.

The proof proceeds in four completely elementary stages (with no dominated convergence,
no improper integrals on `ℝ`, and no `native_decide`):

1. Elementary trigonometric bounds (`t²/2 - t⁴/24 ≤ 1 - cos t ≤ t²/2`, `2t²/π² ≤ 1 - cos t`
   on `[-π/2, π/2]`) and angular Lipschitz bound on `kernelProdRe (r * exp (I * θ))`.
2. Direct finite-`e` polar comparison on `0 < r < 3/4` split at `d = 2⁻³²`, comparing
   `e^(-3/2) * firstVariationL (3/4) e` directly to `(384 * √2 / π) * integralI (3/4)` using
   the exact quadratic integral on `[-u₀, u₀] ⊆ [-2¹⁸, 2¹⁸]`.
3. Pure-integer 96-cell (`1/128` dyadic grid) witness certificate proving `integralI (3/4) < -1 / 500`,
   using quasi-convexity of `polyQ s = 1 - 45s + 210s² - 210s³ + 45s⁴ - s⁵` on `[0, 9/16]` and
   multiplication-only kernel `decide` verification (sum `-2763`, `500 * (-2763) = -1381500 < -2^20`).
4. Combination with `perturbation_reduction_three_quarters` and `384 * √2 / π > 96`.
-/

@[expose] public section

open MeasureTheory Complex Filter Topology
open scoped Real ENNReal

namespace TruthMines.LuQiKengBergmanZeros

/-! ### Part 1: Elementary trigonometric, continuity, and kernel-derivative bounds -/

lemma one_sub_cos_le_sq_div_two (t : ℝ) : 1 - Real.cos t ≤ t ^ 2 / 2 := by
  suffices h : ∀ x : ℝ, 0 ≤ x → 1 - Real.cos x ≤ x ^ 2 / 2 by
    rcases le_total 0 t with ht | ht
    · exact h t ht
    · have := h (-t) (by linarith)
      simpa [Real.cos_neg] using this
  intro x hx
  let g : ℝ → ℝ := fun s ↦ s ^ 2 / 2 - (1 - Real.cos s)
  have hg_mono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (by unfold g; fun_prop : Continuous g).continuousOn
    · exact (by unfold g; fun_prop : Differentiable ℝ g).differentiableOn
    · intro s hs
      have hderiv : HasDerivAt g (s - Real.sin s) s := by
        have h1 : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) s s := by
          simpa using ((hasDerivAt_pow 2 s).div_const 2)
        have h2 : HasDerivAt (fun u : ℝ ↦ 1 - Real.cos u) (Real.sin s) s := by
          simpa using (hasDerivAt_const s (1 : ℝ)).fun_sub (Real.hasDerivAt_cos s)
        exact h1.fun_sub h2
      rw [hderiv.deriv]
      exact sub_nonneg.mpr (Real.sin_le (le_of_lt (by simpa using hs)))
  have h0 := hg_mono (Set.mem_Ici.mpr le_rfl) hx hx
  simp only [g, zero_pow (by norm_num : 2 ≠ 0), zero_div, Real.cos_zero, sub_self] at h0
  linarith

lemma sq_div_two_sub_quartic_le_one_sub_cos (t : ℝ) :
    t ^ 2 / 2 - t ^ 4 / 24 ≤ 1 - Real.cos t := by
  suffices h : ∀ x : ℝ, 0 ≤ x → x ^ 2 / 2 - x ^ 4 / 24 ≤ 1 - Real.cos x by
    rcases le_total 0 t with ht | ht
    · exact h t ht
    · have h1 := h (-t) (by linarith)
      have h2 : (-t) ^ 2 = t ^ 2 := by ring
      have h4 : (-t) ^ 4 = t ^ 4 := by ring
      rw [h2, h4, Real.cos_neg] at h1
      exact h1
  intro x hx
  have hsin : ∀ y : ℝ, 0 ≤ y → y - y ^ 3 / 6 ≤ Real.sin y := by
    intro y hy
    let g1 : ℝ → ℝ := fun s ↦ Real.sin s - (s - s ^ 3 / 6)
    have hg1_mono : MonotoneOn g1 (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (by unfold g1; fun_prop : Continuous g1).continuousOn
      · exact (by unfold g1; fun_prop : Differentiable ℝ g1).differentiableOn
      · intro s _
        have hderiv : HasDerivAt g1 (Real.cos s - (1 - s ^ 2 / 2)) s := by
          have h1 : HasDerivAt (fun u : ℝ ↦ u ^ 3 / 6) (s ^ 2 / 2) s := by
            have := (hasDerivAt_pow 3 s).div_const (6 : ℝ)
            convert this using 1; ring
          have h2 : HasDerivAt (fun u : ℝ ↦ u - u ^ 3 / 6) (1 - s ^ 2 / 2) s :=
            (hasDerivAt_id s).fun_sub h1
          exact (Real.hasDerivAt_sin s).fun_sub h2
        rw [hderiv.deriv]
        linarith [one_sub_cos_le_sq_div_two s]
    have h0 := hg1_mono (Set.mem_Ici.mpr le_rfl) hy hy
    simp only [g1, Real.sin_zero, zero_pow (by norm_num : 3 ≠ 0), zero_div, sub_self] at h0
    linarith
  let g2 : ℝ → ℝ := fun s ↦ (1 - Real.cos s) - (s ^ 2 / 2 - s ^ 4 / 24)
  have hg2_mono : MonotoneOn g2 (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (by unfold g2; fun_prop : Continuous g2).continuousOn
    · exact (by unfold g2; fun_prop : Differentiable ℝ g2).differentiableOn
    · intro s hs
      have hderiv : HasDerivAt g2 (Real.sin s - (s - s ^ 3 / 6)) s := by
        have h1 : HasDerivAt (fun u : ℝ ↦ 1 - Real.cos u) (Real.sin s) s := by
          simpa using (hasDerivAt_const s (1 : ℝ)).fun_sub (Real.hasDerivAt_cos s)
        have h2a : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) s s := by
          simpa using (hasDerivAt_pow 2 s).div_const (2 : ℝ)
        have h2b : HasDerivAt (fun u : ℝ ↦ u ^ 4 / 24) (s ^ 3 / 6) s := by
          have := (hasDerivAt_pow 4 s).div_const (24 : ℝ)
          convert this using 1; ring
        exact h1.fun_sub (h2a.fun_sub h2b)
      rw [hderiv.deriv]
      exact sub_nonneg.mpr (hsin s (le_of_lt (by simpa using hs)))
  have h0 := hg2_mono (Set.mem_Ici.mpr le_rfl) hx hx
  simp only [g2, Real.cos_zero, sub_self, zero_pow (by norm_num : 2 ≠ 0),
    zero_pow (by norm_num : 4 ≠ 0), zero_div] at h0
  linarith

lemma two_sq_div_pi_sq_le_one_sub_cos {t : ℝ} (ht : |t| ≤ Real.pi / 2) :
    2 * t ^ 2 / Real.pi ^ 2 ≤ 1 - Real.cos t := by
  have hhalf_nonneg : 0 ≤ |t| / 2 := by positivity
  have hhalf_le : |t| / 2 ≤ Real.pi / 2 := by linarith [abs_nonneg t]
  have hsin_ge : 2 / Real.pi * (|t| / 2) ≤ Real.sin (|t| / 2) :=
    Real.mul_le_sin hhalf_nonneg hhalf_le
  have hsin_eq : 1 - Real.cos t = 2 * Real.sin (|t| / 2) ^ 2 := by
    have h1 : Real.cos t = Real.cos (2 * (|t| / 2)) := by
      rw [show 2 * (|t| / 2) = |t| by ring, Real.cos_abs]
    rw [h1, Real.cos_two_mul', Real.cos_sq']
    ring
  rw [hsin_eq]
  have hsimp : 2 / Real.pi * (|t| / 2) = |t| / Real.pi := by
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi]
  rw [hsimp] at hsin_ge
  have hsq : (|t| / Real.pi) ^ 2 ≤ Real.sin (|t| / 2) ^ 2 := by
    have h0 : 0 ≤ |t| / Real.pi := by positivity
    nlinarith
  have hrew : 2 * t ^ 2 / Real.pi ^ 2 = 2 * (|t| / Real.pi) ^ 2 := by
    rw [div_pow, sq_abs]; ring
  rw [hrew]
  linarith

/-- Continuity of `kernelProdRe` on `unitDisk`. -/
lemma continuousOn_kernelProdRe : ContinuousOn kernelProdRe unitDisk := by
  intro z hz
  have hz_lt : ‖z‖ < 1 := by simpa [unitDisk, Metric.mem_ball] using hz
  have h1_ne : starRingEnd ℂ z ≠ 1 := by
    intro h
    have : ‖starRingEnd ℂ z‖ < 1 := by simpa using hz_lt
    rw [h, norm_one] at this
    exact lt_irrefl 1 this
  have h2_ne : -z ≠ 1 := by
    intro h
    have : ‖-z‖ < 1 := by simpa using hz_lt
    rw [h, norm_one] at this
    exact lt_irrefl 1 this
  have h1 : ContinuousAt (fun w : ℂ ↦ radialKernelG (starRingEnd ℂ w)) z :=
    (hasDerivAt_radialKernelG h1_ne).continuousAt.comp
      (f := fun w : ℂ ↦ starRingEnd ℂ w) Complex.continuous_conj.continuousAt
  have h2 : ContinuousAt (fun w : ℂ ↦ radialKernelG (-w)) z :=
    (hasDerivAt_radialKernelG h2_ne).continuousAt.comp
      (f := fun w : ℂ ↦ -w) continuous_neg.continuousAt
  exact (Complex.continuous_re.continuousAt.comp (h1.mul h2)).continuousWithinAt

/-- Continuity of `θ ↦ kernelProdRe (r * exp (θ * I))` for `0 ≤ r < 1`. -/
lemma continuous_kernelProdRe_polar {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Continuous (fun θ : ℝ ↦ kernelProdRe ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) := by
  have hmap : Continuous (fun θ : ℝ ↦ (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by fun_prop
  have hmaps : Set.MapsTo (fun θ : ℝ ↦ (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) Set.univ unitDisk := by
    intro θ _
    rw [unitDisk, Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hr0, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hr1
  exact continuousOn_univ.mp (continuousOn_kernelProdRe.comp hmap.continuousOn hmaps)

/-- Joint continuity of `(r, θ) ↦ kernelProdRe (r * exp (θ * I))` on `[0, a] × ℝ` for `a < 1`. -/
lemma continuousOn_kernelProdRe_polar {a : ℝ} (ha1 : a < 1) :
    ContinuousOn (fun p : ℝ × ℝ ↦ kernelProdRe ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)))
      (Set.Icc (0 : ℝ) a ×ˢ Set.univ) := by
  have hmap : Continuous (fun p : ℝ × ℝ ↦ (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) := by fun_prop
  have hmaps : Set.MapsTo (fun p : ℝ × ℝ ↦ (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))
      (Set.Icc (0 : ℝ) a ×ˢ Set.univ) unitDisk := by
    intro ⟨r, θ⟩ ⟨⟨hr0, hra⟩, _⟩
    rw [unitDisk, Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hr0, Complex.norm_exp_ofReal_mul_I, mul_one]
    linarith
  exact continuousOn_kernelProdRe.comp hmap.continuousOn hmaps

lemma abs_kernelProdRe_le {a : ℝ} (ha1 : a < 1) {z : ℂ} (hz : ‖z‖ ≤ a) :
    |kernelProdRe z| ≤ radialKernelGReal a ^ 2 := by
  unfold kernelProdRe
  have h1 : ‖radialKernelG (starRingEnd ℂ z)‖ ≤ radialKernelGReal a :=
    norm_radialKernelG_le ha1 (by simpa using hz)
  have h2 : ‖radialKernelG (-z)‖ ≤ radialKernelGReal a :=
    norm_radialKernelG_le ha1 (by simpa using hz)
  calc
    |(radialKernelG (starRingEnd ℂ z) * radialKernelG (-z)).re|
      ≤ ‖radialKernelG (starRingEnd ℂ z) * radialKernelG (-z)‖ := Complex.abs_re_le_norm _
    _ = ‖radialKernelG (starRingEnd ℂ z)‖ * ‖radialKernelG (-z)‖ := norm_mul _ _
    _ ≤ radialKernelGReal a * radialKernelGReal a :=
        mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
    _ = radialKernelGReal a ^ 2 := by ring

lemma abs_kernelProdRe_polar_sub_le {a r : ℝ} (ha1 : a < 1) (hr0 : 0 ≤ r) (hra : r ≤ a)
    (θ₁ θ₂ : ℝ) :
    |kernelProdRe ((r : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I)) -
      kernelProdRe ((r : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I))| ≤
      2 * r * radialKernelGReal a * radialKernelG'Real a * |θ₁ - θ₂| := by
  let g : ℝ → ℂ := fun θ ↦
    radialKernelG ((r : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I))) *
    radialKernelG (-((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
  let g' : ℝ → ℂ := fun θ ↦
    radialKernelG' ((r : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I))) *
      ((r : ℂ) * (Complex.exp (-((θ : ℂ) * Complex.I)) * (-Complex.I))) *
      radialKernelG (-((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) +
    radialKernelG ((r : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I))) *
      (radialKernelG' (-((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
        (-((r : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I))))
  have hnorm_exp : ∀ θ : ℝ, ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 :=
    fun θ ↦ Complex.norm_exp_ofReal_mul_I θ
  have hnorm_exp_neg : ∀ θ : ℝ, ‖Complex.exp (-((θ : ℂ) * Complex.I))‖ = 1 := fun θ ↦ by
    rw [show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I (-θ)
  have hderiv : ∀ θ : ℝ, HasDerivAt g (g' θ) θ := by
    intro θ
    have h1_lt : ‖(r : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I))‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0, hnorm_exp_neg]
      linarith
    have h2_lt : ‖-((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ < 1 := by
      rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0, hnorm_exp]
      linarith
    have h1_ne : (r : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)) ≠ 1 :=
      fun h ↦ by rw [h, norm_one] at h1_lt; exact lt_irrefl 1 h1_lt
    have h2_ne : -((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ≠ 1 :=
      fun h ↦ by rw [h, norm_one] at h2_lt; exact lt_irrefl 1 h2_lt
    have hd_ofReal : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 θ := Complex.ofRealCLM.hasDerivAt
    have hd_pos_arg : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * Complex.I) Complex.I θ := by
      simpa using hd_ofReal.mul_const Complex.I
    have hd_neg_arg : HasDerivAt (fun s : ℝ ↦ -((s : ℂ) * Complex.I)) (-Complex.I) θ := by
      simpa [mul_neg] using hd_ofReal.mul_const (-Complex.I)
    have hd_exp_pos : HasDerivAt (fun s : ℝ ↦ Complex.exp ((s : ℂ) * Complex.I))
        (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) θ :=
      hd_pos_arg.cexp
    have hd_exp_neg : HasDerivAt (fun s : ℝ ↦ Complex.exp (-((s : ℂ) * Complex.I)))
        (Complex.exp (-((θ : ℂ) * Complex.I)) * (-Complex.I)) θ :=
      hd_neg_arg.cexp
    have hd1_in : HasDerivAt (fun s : ℝ ↦ (r : ℂ) * Complex.exp (-((s : ℂ) * Complex.I)))
        ((r : ℂ) * (Complex.exp (-((θ : ℂ) * Complex.I)) * (-Complex.I))) θ :=
      hd_exp_neg.const_mul (r : ℂ)
    have hd2_in : HasDerivAt (fun s : ℝ ↦ -((r : ℂ) * Complex.exp ((s : ℂ) * Complex.I)))
        (-((r : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I))) θ := by
      have := hd_exp_pos.const_mul (-(r : ℂ))
      convert this using 1 <;> [ext s; skip] <;> ring
    exact (hasDerivAt_radialKernelG_comp_real hd1_in h1_ne).mul
      (hasDerivAt_radialKernelG_comp_real hd2_in h2_ne)
  have hbound : ∀ θ : ℝ, ‖g' θ‖ ≤ 2 * r * radialKernelGReal a * radialKernelG'Real a := by
    intro θ
    have h1_le : ‖(r : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I))‖ ≤ a := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0, hnorm_exp_neg]; linarith
    have h2_le : ‖-((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ a := by
      rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0, hnorm_exp]; linarith
    have hG1 := norm_radialKernelG_le ha1 h1_le
    have hG2 := norm_radialKernelG_le ha1 h2_le
    have hG'1 := norm_radialKernelG'_le ha1 h1_le
    have hG'2 := norm_radialKernelG'_le ha1 h2_le
    have hM0_pos : 0 ≤ radialKernelGReal a := (norm_nonneg _).trans hG1
    have hM1_pos : 0 ≤ radialKernelG'Real a := (norm_nonneg _).trans hG'1
    calc
      ‖g' θ‖ ≤ ‖radialKernelG' ((r : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I))) *
          ((r : ℂ) * (Complex.exp (-((θ : ℂ) * Complex.I)) * (-Complex.I))) *
          radialKernelG (-((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))‖ +
          ‖radialKernelG ((r : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I))) *
          (radialKernelG' (-((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
            (-((r : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I))))‖ :=
          norm_add_le _ _
      _ = ‖radialKernelG' ((r : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)))‖ * r *
          ‖radialKernelG (-((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))‖ +
          ‖radialKernelG ((r : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)))‖ *
          (‖radialKernelG' (-((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))‖ * r) := by
          simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0,
            hnorm_exp, hnorm_exp_neg, Complex.norm_I, mul_one]
      _ ≤ radialKernelG'Real a * r * radialKernelGReal a +
          radialKernelGReal a * (radialKernelG'Real a * r) := by gcongr
      _ = 2 * r * radialKernelGReal a * radialKernelG'Real a := by ring
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun θ _ ↦ (hderiv θ).hasDerivWithinAt) (fun θ _ ↦ hbound θ) convex_univ
    (Set.mem_univ θ₂) (Set.mem_univ θ₁)
  have hg_re : ∀ θ : ℝ, (g θ).re = kernelProdRe ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
    intro θ
    unfold g kernelProdRe
    congr 2
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I, mul_neg]
  rw [← hg_re θ₁, ← hg_re θ₂, ← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans (by simpa [Real.norm_eq_abs] using hmvt)

/-! ### Part 2: Polar coordinates and direct finite-`e` comparison -/

/-- The degree-5 polynomial `Q(s) = 1 - 45s + 210s² - 210s³ + 45s⁴ - s⁵` such that
`Re ((1 - i r)² / (1 + i r)⁸) = Q(r²) / (1 + r²)⁸`. -/
def polyQ (s : ℝ) : ℝ :=
  1 - 45 * s + 210 * s ^ 2 - 210 * s ^ 3 + 45 * s ^ 4 - s ^ 5

/-- Integrand of `I(a) = ∫₀ᵃ √(r(a-r)) (a-r) (1-r) Re((1-ir)²/(1+ir)⁸) dr`. -/
noncomputable def integrandI (a r : ℝ) : ℝ :=
  Real.sqrt (r * (a - r)) * (a - r) * (1 - r) * (polyQ (r ^ 2) / (1 + r ^ 2) ^ 8)

/-- The limiting integral `I(a)` of Section 4. -/
noncomputable def integralI (a : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..a, integrandI a r

lemma kernelProdRe_imaginary (r : ℝ) :
    kernelProdRe ((r : ℂ) * Complex.I) = 144 * (polyQ (r ^ 2) / (1 + r ^ 2) ^ 8) ∧
    kernelProdRe (-((r : ℂ) * Complex.I)) = 144 * (polyQ (r ^ 2) / (1 + r ^ 2) ^ 8) := by
  have hden_ne : (1 + (r : ℂ) * Complex.I) ≠ 0 := by
    intro h
    have := congr_arg Complex.re h
    simp at this
  have hprod : (1 + (r : ℂ) * Complex.I) * (1 - (r : ℂ) * Complex.I) = ((1 + r ^ 2 : ℝ) : ℂ) := by
    push_cast; ring_nf; simp [Complex.I_sq]
  have hre10 : ((1 - (r : ℂ) * Complex.I) ^ 10).re = polyQ (r ^ 2) := by
    have hpow : (1 - (r : ℂ) * Complex.I) ^ 10 =
        ((1 - 45 * r ^ 2 + 210 * r ^ 4 - 210 * r ^ 6 + 45 * r ^ 8 - r ^ 10 : ℝ) : ℂ) +
        ((-10 * r + 120 * r ^ 3 - 252 * r ^ 5 + 120 * r ^ 7 - 10 * r ^ 9 : ℝ) : ℂ) * Complex.I := by
      have h2 : (1 - (r : ℂ) * Complex.I) ^ 2 = (1 - (r : ℂ) ^ 2) + (-2 * (r : ℂ)) * Complex.I := by
        ring_nf; simp [Complex.I_sq]; ring
      have h10 : (1 - (r : ℂ) * Complex.I) ^ 10 =
          (((1 - (r : ℂ) * Complex.I) ^ 2) ^ 2) ^ 2 * (1 - (r : ℂ) * Complex.I) ^ 2 := by ring
      rw [h10, h2]
      push_cast
      ring_nf
      simp only [Complex.I_sq, show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring,
        show Complex.I ^ 4 = 1 by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]; norm_num,
        show Complex.I ^ 5 = Complex.I by rw [pow_succ, show Complex.I ^ 4 = 1 by
          rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]; norm_num]; ring]
      ring
    rw [hpow, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    unfold polyQ
    ring
  have hpos : kernelProdRe ((r : ℂ) * Complex.I) = 144 * (polyQ (r ^ 2) / (1 + r ^ 2) ^ 8) := by
    unfold kernelProdRe radialKernelG
    have hconj : starRingEnd ℂ ((r : ℂ) * Complex.I) = -((r : ℂ) * Complex.I) := by
      rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
    rw [hconj]
    have halg : (12 * (1 + -((r : ℂ) * Complex.I)) / (1 - -((r : ℂ) * Complex.I)) ^ 4) *
        (12 * (1 + -((r : ℂ) * Complex.I)) / (1 - -((r : ℂ) * Complex.I)) ^ 4) =
        ((144 / (1 + r ^ 2) ^ 8 : ℝ) : ℂ) * (1 - (r : ℂ) * Complex.I) ^ 10 := by
      have h1 : (1 - -((r : ℂ) * Complex.I)) = 1 + (r : ℂ) * Complex.I := by ring
      have h2 : (1 + -((r : ℂ) * Complex.I)) = 1 - (r : ℂ) * Complex.I := by ring
      rw [h1, h2]
      have hr2_ne : (((1 + r ^ 2 : ℝ) : ℂ)) ≠ 0 := by
        exact_mod_cast (by positivity : (0 : ℝ) < 1 + r ^ 2).ne'
      have hprod8 : (1 + (r : ℂ) * Complex.I) ^ 8 * (1 - (r : ℂ) * Complex.I) ^ 8 =
          (((1 + r ^ 2 : ℝ) : ℂ)) ^ 8 := by
        rw [← mul_pow, hprod]
      have hcast : ((144 / (1 + r ^ 2) ^ 8 : ℝ) : ℂ) = 144 / (((1 + r ^ 2 : ℝ) : ℂ)) ^ 8 := by
        push_cast; rfl
      rw [hcast, div_mul_div_comm, div_mul_eq_mul_div,
        div_eq_div_iff (mul_ne_zero (pow_ne_zero 4 hden_ne) (pow_ne_zero 4 hden_ne))
          (pow_ne_zero 8 hr2_ne)]
      calc
        12 * (1 - (r : ℂ) * Complex.I) * (12 * (1 - (r : ℂ) * Complex.I)) *
            (((1 + r ^ 2 : ℝ) : ℂ)) ^ 8
          = 144 * (1 - (r : ℂ) * Complex.I) ^ 2 *
              ((1 + (r : ℂ) * Complex.I) ^ 8 * (1 - (r : ℂ) * Complex.I) ^ 8) := by
            rw [← hprod8]; ring
        _ = 144 * (1 - (r : ℂ) * Complex.I) ^ 10 *
              ((1 + (r : ℂ) * Complex.I) ^ 4 * (1 + (r : ℂ) * Complex.I) ^ 4) := by ring
    rw [halg, Complex.re_ofReal_mul, hre10]
    ring
  have hneg : kernelProdRe (-((r : ℂ) * Complex.I)) = kernelProdRe ((r : ℂ) * Complex.I) := by
    unfold kernelProdRe radialKernelG
    have hconj1 : starRingEnd ℂ (-((r : ℂ) * Complex.I)) = (r : ℂ) * Complex.I := by
      rw [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
    have hconj2 : starRingEnd ℂ ((r : ℂ) * Complex.I) = -((r : ℂ) * Complex.I) := by
      rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
    rw [hconj1, hconj2, neg_neg]
    have hstar : (12 * (1 + (r : ℂ) * Complex.I) / (1 - (r : ℂ) * Complex.I) ^ 4) *
        (12 * (1 + (r : ℂ) * Complex.I) / (1 - (r : ℂ) * Complex.I) ^ 4) =
        starRingEnd ℂ ((12 * (1 + -((r : ℂ) * Complex.I)) / (1 - -((r : ℂ) * Complex.I)) ^ 4) *
          (12 * (1 + -((r : ℂ) * Complex.I)) / (1 - -((r : ℂ) * Complex.I)) ^ 4)) := by
      simp [map_mul, map_div₀, map_pow, map_add, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [hstar, Complex.conj_re]
  exact ⟨hpos, hneg.trans hpos⟩

lemma abs_polyQ_div_le_one (r : ℝ) : |polyQ (r ^ 2) / (1 + r ^ 2) ^ 8| ≤ 1 := by
  have h1 := (kernelProdRe_imaginary r).1
  have hnorm : ‖(1 - (r : ℂ) * Complex.I) ^ 2 / (1 + (r : ℂ) * Complex.I) ^ 8‖ ≤ 1 := by
    have hn1 : ‖1 - (r : ℂ) * Complex.I‖ = ‖1 + (r : ℂ) * Complex.I‖ := by
      have : 1 - (r : ℂ) * Complex.I = starRingEnd ℂ (1 + (r : ℂ) * Complex.I) := by
        simp [Complex.conj_ofReal, Complex.conj_I, sub_eq_add_neg]
      rw [this, Complex.norm_conj]
    have hge1 : 1 ≤ ‖1 + (r : ℂ) * Complex.I‖ := by
      calc (1 : ℝ) = |(1 + (r : ℂ) * Complex.I).re| := by simp
        _ ≤ ‖1 + (r : ℂ) * Complex.I‖ := Complex.abs_re_le_norm _
    rw [norm_div, norm_pow, norm_pow, hn1]
    have hpos : 0 < ‖1 + (r : ℂ) * Complex.I‖ := lt_of_lt_of_le zero_lt_one hge1
    rw [div_le_one (pow_pos hpos 8)]
    exact pow_le_pow_right₀ hge1 (by norm_num)
  have hre : ((1 - (r : ℂ) * Complex.I) ^ 2 / (1 + (r : ℂ) * Complex.I) ^ 8).re =
      polyQ (r ^ 2) / (1 + r ^ 2) ^ 8 := by
    have hk : kernelProdRe ((r : ℂ) * Complex.I) =
        144 * ((1 - (r : ℂ) * Complex.I) ^ 2 / (1 + (r : ℂ) * Complex.I) ^ 8).re := by
      unfold kernelProdRe radialKernelG
      have hconj : starRingEnd ℂ ((r : ℂ) * Complex.I) = -((r : ℂ) * Complex.I) := by
        rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
      rw [hconj]
      have halg : (12 * (1 + -((r : ℂ) * Complex.I)) / (1 - -((r : ℂ) * Complex.I)) ^ 4) *
          (12 * (1 + -((r : ℂ) * Complex.I)) / (1 - -((r : ℂ) * Complex.I)) ^ 4) =
          ((144 : ℝ) : ℂ) * ((1 - (r : ℂ) * Complex.I) ^ 2 / (1 + (r : ℂ) * Complex.I) ^ 8) := by
        rw [div_mul_div_comm, mul_div_assoc']
        push_cast
        congr 1 <;> ring
      rw [halg, Complex.re_ofReal_mul]
    linarith
  rw [← hre]
  exact (Complex.abs_re_le_norm _).trans hnorm

/-- Rescaled polar perturbation `H_e(r, u) = max (a - r - (1 - e) * r * ((1 - cos(√e u)) / e)) 0`. -/
noncomputable def H_e (a e r u : ℝ) : ℝ :=
  max (a - r - (1 - e) * r * ((1 - Real.cos (Real.sqrt e * u)) / e)) 0

/-- Limiting quadratic profile `H_0(r, u) = max (a - r - r * u^2 / 2) 0`. -/
noncomputable def H_0 (a r u : ℝ) : ℝ :=
  max (a - r - r * u ^ 2 / 2) 0

/-- Polar inner angular integral `Φ_e(r)` on `[-π/(2√e), π/(2√e)]` summed over `σ = ±1`. -/
noncomputable def Phi_e (a e r : ℝ) : ℝ :=
  (∫ u in (-Real.pi / (2 * Real.sqrt e))..(Real.pi / (2 * Real.sqrt e)),
    H_e a e r u * kernelProdRe ((r : ℂ) * Complex.exp (((Real.pi / 2 + Real.sqrt e * u : ℝ) : ℂ) * Complex.I))) +
  (∫ u in (-Real.pi / (2 * Real.sqrt e))..(Real.pi / (2 * Real.sqrt e)),
    H_e a e r u * kernelProdRe ((r : ℂ) * Complex.exp (((-Real.pi / 2 + Real.sqrt e * u : ℝ) : ℂ) * Complex.I)))

/-- Polar representation of `e^(-3/2) * firstVariationL a e` (Equation (3) of `main.tex`). -/
lemma firstVariationL_polar {a e : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (he0 : 0 < e) (he1 : e < 1) :
    (e * Real.sqrt e)⁻¹ * firstVariationL a e =
      (1 / Real.pi) * ∫ r in (0 : ℝ)..a, (1 - r) * r * Phi_e a e r := by
  let g : ℂ → ℝ := fun z ↦ ((2 * Real.pi)⁻¹ * (2 * radialWeight z * hPert a e z)) * kernelProdRe z
  have hrestrict : firstVariationL a e = ∫ z in Metric.ball (0 : ℂ) a, g z := by
    unfold firstVariationL
    rw [← MeasureTheory.integral_indicator measurableSet_unitDisk,
      ← MeasureTheory.integral_indicator measurableSet_ball]
    congr 1
    ext z
    by_cases h1 : z ∈ Metric.ball (0 : ℂ) a
    · have h2 : z ∈ unitDisk := Metric.ball_subset_ball ha1.le h1
      rw [Set.indicator_of_mem h2, Set.indicator_of_mem h1]
    · rw [Set.indicator_of_notMem h1]
      by_cases h2 : z ∈ unitDisk
      · rw [Set.indicator_of_mem h2]
        have hza : a ≤ ‖z‖ := by
          simpa [Metric.mem_ball, dist_zero_right, not_lt] using h1
        simp [hPert_eq_zero_of_le_norm he0.le he1.le hza]
      · rw [Set.indicator_of_notMem h2]
  -- Switch to polar coordinates
  rw [hrestrict, ← MeasureTheory.integral_indicator measurableSet_ball,
    ← Complex.integral_comp_polarCoord_symm]
  rw [polarCoord_target]
  let G : ℝ → ℝ → ℝ := fun r θ ↦
    (1 - r) * r * hPert a e ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
      kernelProdRe ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
  have hpolar_symm : ∀ p : ℝ × ℝ,
      (Complex.polarCoord.symm p : ℂ) = (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) := by
    intro ⟨r, θ⟩
    simp [Complex.polarCoord_symm_apply, Complex.exp_mul_I, mul_add]
  have hcongr_prod : Set.EqOn
      (fun p : ℝ × ℝ ↦ p.1 • (Metric.ball (0 : ℂ) a).indicator g (Complex.polarCoord.symm p))
      (fun p : ℝ × ℝ ↦ (Set.Ioo (0 : ℝ) a ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator
        (fun q : ℝ × ℝ ↦ Real.pi⁻¹ * G q.1 q.2) p)
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) := by
    intro ⟨r, θ⟩ ⟨hr0, hθ⟩
    have hr0' : 0 < r := hr0
    have hnorm : ‖(Complex.polarCoord.symm (r, θ) : ℂ)‖ = r := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hr0']
    by_cases hra : r < a
    · have hmem1 : (Complex.polarCoord.symm (r, θ) : ℂ) ∈ Metric.ball (0 : ℂ) a := by
        rw [Metric.mem_ball, dist_zero_right, hnorm]; exact hra
      have hmem2 : (r, θ) ∈ Set.Ioo (0 : ℝ) a ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨⟨hr0', hra⟩, hθ⟩
      dsimp only
      rw [Set.indicator_of_mem hmem1, Set.indicator_of_mem hmem2, smul_eq_mul]
      simp only [g, G, radialWeight]
      rw [hnorm, hpolar_symm]
      have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp [hpi_ne]
    · have hmem1 : (Complex.polarCoord.symm (r, θ) : ℂ) ∉ Metric.ball (0 : ℂ) a := by
        rw [Metric.mem_ball, dist_zero_right, hnorm]; exact hra
      have hmem2 : (r, θ) ∉ Set.Ioo (0 : ℝ) a ×ˢ Set.Ioo (-Real.pi) Real.pi :=
        fun h ↦ hra h.1.2
      dsimp only
      rw [Set.indicator_of_notMem hmem1, Set.indicator_of_notMem hmem2, smul_zero]
  rw [MeasureTheory.setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hcongr_prod]
  have hsub : Set.Ioo (0 : ℝ) a ×ˢ Set.Ioo (-Real.pi) Real.pi ⊆
      Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi :=
    Set.prod_mono Set.Ioo_subset_Ioi_self le_rfl
  rw [MeasureTheory.setIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
    Set.inter_eq_right.mpr hsub]
  -- Continuity of G on [0, a] × [-π, π] gives integrability on Ioo 0 a ×ˢ Ioo (-π) π
  have hG_cont : ContinuousOn (fun q : ℝ × ℝ ↦ Real.pi⁻¹ * G q.1 q.2)
      (Set.Icc (0 : ℝ) a ×ˢ Set.Icc (-Real.pi) Real.pi) := by
    have hK := (continuousOn_kernelProdRe_polar ha1).mono
      (Set.prod_mono le_rfl (Set.subset_univ (Set.Icc (-Real.pi) Real.pi)))
    have hrest : ContinuousOn (fun q : ℝ × ℝ ↦ Real.pi⁻¹ * ((1 - q.1) * q.1 *
        hPert a e ((q.1 : ℂ) * Complex.exp ((q.2 : ℂ) * Complex.I))))
        (Set.Icc (0 : ℝ) a ×ˢ Set.Icc (-Real.pi) Real.pi) := by
      unfold hPert; fun_prop
    exact (hrest.mul hK).congr (fun ⟨r, θ⟩ _ ↦ by simp only [Pi.mul_apply, G]; ring)
  have hG_int : IntegrableOn (fun q : ℝ × ℝ ↦ Real.pi⁻¹ * G q.1 q.2)
      (Set.Ioo (0 : ℝ) a ×ˢ Set.Ioo (-Real.pi) Real.pi) :=
    (hG_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
  -- Apply Fubini
  rw [Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ hG_int]
  have houter : ∫ r in Set.Ioo (0 : ℝ) a, ∫ θ in Set.Ioo (-Real.pi) Real.pi, Real.pi⁻¹ * G r θ =
      ∫ r in (0 : ℝ)..a, ∫ θ in (-Real.pi)..Real.pi, Real.pi⁻¹ * G r θ := by
    rw [intervalIntegral.integral_of_le ha0.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo (fun r _ ↦ ?_)
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
  rw [houter]
  -- For each r ∈ (0, a), rewrite the θ-integral via the two half-circles and t = √e * u
  have hinner : ∀ r ∈ Set.Ioo (0 : ℝ) a,
      (e * Real.sqrt e)⁻¹ * (∫ θ in (-Real.pi)..Real.pi, Real.pi⁻¹ * G r θ) =
      (1 / Real.pi) * ((1 - r) * r * Phi_e a e r) := by
    intro r ⟨hr0, hra⟩
    have hcont_r : Continuous (fun θ : ℝ ↦ G r θ) := by
      have hK := continuous_kernelProdRe_polar hr0.le (hra.trans ha1)
      have hrest : Continuous (fun θ : ℝ ↦
          (1 - r) * r * hPert a e ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) := by
        unfold hPert; fun_prop
      exact hrest.mul hK
    rw [intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hcont_r.intervalIntegrable (-Real.pi) 0) (hcont_r.intervalIntegrable 0 Real.pi)]
    have hshift_pos : ∫ θ in (0 : ℝ)..Real.pi, G r θ =
        ∫ t in (-Real.pi / 2)..(Real.pi / 2), G r (Real.pi / 2 + t) := by
      rw [intervalIntegral.integral_comp_add_left (fun θ ↦ G r θ) (Real.pi / 2),
        show Real.pi / 2 + -Real.pi / 2 = 0 by ring,
        show Real.pi / 2 + Real.pi / 2 = Real.pi by ring]
    have hshift_neg : ∫ θ in (-Real.pi)..(0 : ℝ), G r θ =
        ∫ t in (-Real.pi / 2)..(Real.pi / 2), G r (-Real.pi / 2 + t) := by
      rw [intervalIntegral.integral_comp_add_left (fun θ ↦ G r θ) (-Real.pi / 2),
        show -Real.pi / 2 + -Real.pi / 2 = -Real.pi by ring,
        show -Real.pi / 2 + Real.pi / 2 = 0 by ring]
    have hhPert_eq : ∀ (σ : ℝ), (σ = 1 ∨ σ = -1) → ∀ t ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2),
        hPert a e ((r : ℂ) * Complex.exp (((σ * (Real.pi / 2) + t : ℝ) : ℂ) * Complex.I)) =
          e * H_e a e r (t / Real.sqrt e) := by
      intro σ hσ t ⟨ht1, ht2⟩
      have hnorm : ‖(r : ℂ) * Complex.exp (((σ * (Real.pi / 2) + t : ℝ) : ℂ) * Complex.I)‖ = r := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have him : |((r : ℂ) * Complex.exp (((σ * (Real.pi / 2) + t : ℝ) : ℂ) * Complex.I)).im| =
          r * Real.cos t := by
        rw [Complex.exp_mul_I, mul_add]
        simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, zero_mul, add_zero, zero_add, mul_one]
        rw [abs_mul, abs_of_pos hr0]
        congr 1
        have hcos0 : 0 ≤ Real.cos t := Real.cos_nonneg_of_mem_Icc ⟨by linarith, ht2⟩
        rcases hσ with rfl | rfl
        · rw [one_mul, add_comm, Real.sin_add_pi_div_two, abs_of_nonneg hcos0]
        · rw [show (-1 : ℝ) * (Real.pi / 2) + t = t - Real.pi / 2 by ring,
            Real.sin_sub_pi_div_two, abs_neg, abs_of_nonneg hcos0]
      unfold hPert H_e
      rw [hnorm, him, mul_div_cancel₀ _ (Real.sqrt_pos.mpr he0).ne']
      have hlin : a * e + (1 - e) * (r * Real.cos t) - r =
          e * (a - r - (1 - e) * r * ((1 - Real.cos t) / e)) := by
        have he_ne : e ≠ 0 := he0.ne'
        field_simp [he_ne]; ring
      rw [hlin, eq_comm, mul_max_of_nonneg _ _ he0.le, mul_zero]
    have hsub_half : ∀ (σ : ℝ), (σ = 1 ∨ σ = -1) →
        ∫ t in (-Real.pi / 2)..(Real.pi / 2), G r (σ * (Real.pi / 2) + t) =
        (e * Real.sqrt e) * ((1 - r) * r *
          ∫ u in (-Real.pi / (2 * Real.sqrt e))..(Real.pi / (2 * Real.sqrt e)),
            H_e a e r u * kernelProdRe ((r : ℂ) * Complex.exp (((σ * (Real.pi / 2) + Real.sqrt e * u : ℝ) : ℂ) * Complex.I))) := by
      intro σ hσ
      have hcongr_t : Set.EqOn
          (fun t ↦ G r (σ * (Real.pi / 2) + t))
          (fun t ↦ (e * ((1 - r) * r)) *
            (H_e a e r (t / Real.sqrt e) *
              kernelProdRe ((r : ℂ) * Complex.exp (((σ * (Real.pi / 2) + t : ℝ) : ℂ) * Complex.I))))
          (Set.uIcc (-Real.pi / 2) (Real.pi / 2)) := by
        intro t ht
        rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at ht
        simp only [G, hhPert_eq σ hσ t ht]
        ring
      rw [intervalIntegral.integral_congr hcongr_t, intervalIntegral.integral_const_mul]
      have hsq_pos : 0 < Real.sqrt e := Real.sqrt_pos.mpr he0
      have hscale := intervalIntegral.integral_comp_mul_left
        (fun t : ℝ ↦ H_e a e r (t / Real.sqrt e) *
          kernelProdRe ((r : ℂ) * Complex.exp (((σ * (Real.pi / 2) + t : ℝ) : ℂ) * Complex.I)))
        (a := -Real.pi / (2 * Real.sqrt e)) (b := Real.pi / (2 * Real.sqrt e)) hsq_pos.ne'
      have h1 : Real.sqrt e * (-Real.pi / (2 * Real.sqrt e)) = -Real.pi / 2 := by
        field_simp [hsq_pos.ne']
      have h2 : Real.sqrt e * (Real.pi / (2 * Real.sqrt e)) = Real.pi / 2 := by
        field_simp [hsq_pos.ne']
      rw [h1, h2] at hscale
      have hsimp_u : ∀ u : ℝ,
          H_e a e r (Real.sqrt e * u / Real.sqrt e) *
            kernelProdRe ((r : ℂ) * Complex.exp (((σ * (Real.pi / 2) + Real.sqrt e * u : ℝ) : ℂ) * Complex.I)) =
          H_e a e r u *
            kernelProdRe ((r : ℂ) * Complex.exp (((σ * (Real.pi / 2) + Real.sqrt e * u : ℝ) : ℂ) * Complex.I)) := by
        intro u; rw [mul_div_cancel_left₀ u hsq_pos.ne']
      simp_rw [hsimp_u] at hscale
      rw [smul_eq_mul] at hscale
      have hmul := congr_arg (fun v : ℝ ↦ Real.sqrt e * v) hscale
      have hinv : Real.sqrt e * ((Real.sqrt e)⁻¹ *
          ∫ x in (-Real.pi / 2)..(Real.pi / 2),
            H_e a e r (x / Real.sqrt e) *
              kernelProdRe ((r : ℂ) * Complex.exp (((σ * (Real.pi / 2) + x : ℝ) : ℂ) * Complex.I))) =
          ∫ x in (-Real.pi / 2)..(Real.pi / 2),
            H_e a e r (x / Real.sqrt e) *
              kernelProdRe ((r : ℂ) * Complex.exp (((σ * (Real.pi / 2) + x : ℝ) : ℂ) * Complex.I)) := by
        rw [← mul_assoc, mul_inv_cancel₀ hsq_pos.ne', one_mul]
      rw [hinv] at hmul
      rw [← hmul]
      ring
    rw [hshift_neg, hshift_pos]
    have hpos_eq := hsub_half 1 (Or.inl rfl)
    have hneg_eq := hsub_half (-1) (Or.inr rfl)
    simp only [one_mul, neg_one_mul, show -(Real.pi / 2) = -Real.pi / 2 by ring] at hpos_eq hneg_eq
    rw [hpos_eq, hneg_eq]
    unfold Phi_e
    set I₁ : ℝ := ∫ u in (-Real.pi / (2 * Real.sqrt e))..(Real.pi / (2 * Real.sqrt e)),
      H_e a e r u * kernelProdRe ((r : ℂ) * Complex.exp (((Real.pi / 2 + Real.sqrt e * u : ℝ) : ℂ) * Complex.I))
    set I₂ : ℝ := ∫ u in (-Real.pi / (2 * Real.sqrt e))..(Real.pi / (2 * Real.sqrt e)),
      H_e a e r u * kernelProdRe ((r : ℂ) * Complex.exp (((-Real.pi / 2 + Real.sqrt e * u : ℝ) : ℂ) * Complex.I))
    have hes_ne : e * Real.sqrt e ≠ 0 := (mul_pos he0 (Real.sqrt_pos.mpr he0)).ne'
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hes_ne, hpi_ne]
    ring
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_of_le ha0.le, intervalIntegral.integral_of_le ha0.le,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo (fun r hr ↦ ?_)
  exact hinner r hr

/-- Exact evaluation of `∫_{-U}^U H_0(a, r, u) du` whenever `√(2(a-r)/r) ≤ U`. -/
lemma integral_H0_eq {a r U : ℝ} (hr0 : 0 < r) (hra : r ≤ a)
    (hU : Real.sqrt (2 * (a - r) / r) ≤ U) :
    ∫ u in (-U)..U, H_0 a r u = (4 * Real.sqrt 2 / 3) * Real.sqrt (r * (a - r)) * (a - r) / r := by
  let u₀ : ℝ := Real.sqrt (2 * (a - r) / r)
  have hu₀0 : 0 ≤ u₀ := Real.sqrt_nonneg _
  have hU0 : 0 ≤ U := hu₀0.trans hU
  have har0 : 0 ≤ a - r := by linarith
  have harg0 : 0 ≤ 2 * (a - r) / r := div_nonneg (by linarith) hr0.le
  have hH0_cont : Continuous (H_0 a r) := by unfold H_0; fun_prop
  have hsplit : ∫ u in (-U)..U, H_0 a r u =
      (∫ u in (-U)..(-u₀), H_0 a r u) + (∫ u in (-u₀)..u₀, H_0 a r u) +
      (∫ u in u₀..U, H_0 a r u) := by
    rw [intervalIntegral.integral_add_adjacent_intervals
      (hH0_cont.intervalIntegrable (-U) (-u₀)) (hH0_cont.intervalIntegrable (-u₀) u₀),
      intervalIntegral.integral_add_adjacent_intervals
      (hH0_cont.intervalIntegrable (-U) u₀) (hH0_cont.intervalIntegrable u₀ U)]
  have hzero_out : ∀ u : ℝ, u₀ ≤ |u| → H_0 a r u = 0 := by
    intro u hu
    unfold H_0
    apply max_eq_right
    have hu2 : u₀ ^ 2 ≤ u ^ 2 := by
      have : u₀ ^ 2 ≤ |u| ^ 2 := by nlinarith
      rwa [sq_abs] at this
    have hu₀_sq : u₀ ^ 2 = 2 * (a - r) / r := Real.sq_sqrt harg0
    rw [hu₀_sq] at hu2
    have hmul : 2 * (a - r) ≤ r * u ^ 2 := by
      have := mul_le_mul_of_nonneg_left hu2 hr0.le
      rwa [mul_div_cancel₀ _ hr0.ne'] at this
    linarith
  have hleft : ∫ u in (-U)..(-u₀), H_0 a r u = 0 := by
    have h0 : Set.EqOn (H_0 a r) (fun _ ↦ (0 : ℝ)) (Set.uIcc (-U) (-u₀)) := by
      intro u hu
      rw [Set.uIcc_of_le (by linarith)] at hu
      exact hzero_out u (by rw [abs_of_nonpos (by linarith [hu.2])]; linarith [hu.2])
    rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]
  have hright : ∫ u in u₀..U, H_0 a r u = 0 := by
    have h0 : Set.EqOn (H_0 a r) (fun _ ↦ (0 : ℝ)) (Set.uIcc u₀ U) := by
      intro u hu
      rw [Set.uIcc_of_le hU] at hu
      exact hzero_out u (by rw [abs_of_nonneg (hu₀0.trans hu.1)]; exact hu.1)
    rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]
  have hmid : ∫ u in (-u₀)..u₀, H_0 a r u = (4 / 3) * (a - r) * u₀ := by
    have hcongr : Set.EqOn (H_0 a r) (fun u ↦ a - r - r * u ^ 2 / 2) (Set.uIcc (-u₀) u₀) := by
      intro u hu
      rw [Set.uIcc_of_le (by linarith)] at hu
      unfold H_0
      apply max_eq_left
      have hu2 : u ^ 2 ≤ u₀ ^ 2 := by nlinarith [hu.1, hu.2]
      have hu₀_sq : u₀ ^ 2 = 2 * (a - r) / r := Real.sq_sqrt harg0
      rw [hu₀_sq] at hu2
      have hmul : r * u ^ 2 ≤ 2 * (a - r) := by
        have := mul_le_mul_of_nonneg_left hu2 hr0.le
        rwa [mul_div_cancel₀ _ hr0.ne'] at this
      linarith
    rw [intervalIntegral.integral_congr hcongr]
    let F : ℝ → ℝ := fun u ↦ (a - r) * u - r * u ^ 3 / 6
    have hderiv : ∀ u ∈ Set.uIcc (-u₀) u₀, HasDerivAt F (a - r - r * u ^ 2 / 2) u := by
      intro u _
      have h1 : HasDerivAt (fun s : ℝ ↦ (a - r) * s) (a - r) u := by
        simpa using (hasDerivAt_id u).const_mul (a - r)
      have h2 : HasDerivAt (fun s : ℝ ↦ r * s ^ 3 / 6) (r * u ^ 2 / 2) u := by
        have := ((hasDerivAt_pow 3 u).const_mul r).div_const (6 : ℝ)
        convert this using 1; ring
      exact h1.fun_sub h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous (fun u : ℝ ↦ a - r - r * u ^ 2 / 2)).intervalIntegrable (-u₀) u₀)]
    simp only [F]
    have hu₀_sq : r * u₀ ^ 2 = 2 * (a - r) := by
      have : u₀ ^ 2 = 2 * (a - r) / r := Real.sq_sqrt harg0
      rw [this, mul_div_cancel₀ _ hr0.ne']
    have hu₀_cube : r * u₀ ^ 3 = 2 * (a - r) * u₀ := by
      calc r * u₀ ^ 3 = (r * u₀ ^ 2) * u₀ := by ring
        _ = 2 * (a - r) * u₀ := by rw [hu₀_sq]
    have hneg_cube : (-u₀) ^ 3 = -(u₀ ^ 3) := by ring
    rw [hneg_cube]
    linear_combination -(1 / 3) * hu₀_cube
  rw [hsplit, hleft, hright, zero_add, add_zero, hmid]
  have hsqrt_id : u₀ = Real.sqrt 2 * Real.sqrt (r * (a - r)) / r := by
    have h1 : 2 * (a - r) / r = 2 * (r * (a - r)) / r ^ 2 := by
      field_simp [hr0.ne']
    rw [show u₀ = Real.sqrt (2 * (a - r) / r) from rfl, h1,
      Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_sq hr0.le]
  rw [hsqrt_id]
  ring

/-- Integrability of `r ↦ (1 - r) * r * Phi_e a e r` on `[0, a]` via Fubini on `[0, a] × [-A, A]`. -/
lemma intervalIntegrable_Phi_e {a e : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (he0 : 0 < e) :
    IntervalIntegrable (fun r ↦ (1 - r) * r * Phi_e a e r) volume 0 a := by
  let A : ℝ := Real.pi / (2 * Real.sqrt e)
  have hA_pos : 0 < A := by positivity
  have hhalf_int : ∀ σ : ℝ,
      IntegrableOn (fun r : ℝ ↦ (1 - r) * r *
        ∫ u in (-A)..A, H_e a e r u *
          kernelProdRe ((r : ℂ) * Complex.exp (((σ * (Real.pi / 2) + Real.sqrt e * u : ℝ) : ℂ) * Complex.I)))
        (Set.Ioc 0 a) := by
    intro σ
    let gK : ℝ × ℝ → ℂ := fun p ↦
      (p.1 : ℂ) * Complex.exp (((σ * (Real.pi / 2) + Real.sqrt e * p.2 : ℝ) : ℂ) * Complex.I)
    let F : ℝ × ℝ → ℝ := fun p ↦
      ((1 - p.1) * p.1 * H_e a e p.1 p.2) * kernelProdRe (gK p)
    have hF_cont : ContinuousOn F (Set.Icc (0 : ℝ) a ×ˢ Set.Icc (-A) A) := by
      have hgK_cont : Continuous gK := by
        unfold gK
        exact (Complex.continuous_ofReal.comp continuous_fst).mul
          (Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp
              (continuous_const.add (continuous_const.mul continuous_snd))).mul continuous_const))
      have hgK_maps : Set.MapsTo gK (Set.Icc (0 : ℝ) a ×ˢ Set.Icc (-A) A) unitDisk := by
        intro ⟨r, u⟩ ⟨⟨hr0, hra⟩, _⟩
        rw [unitDisk, Metric.mem_ball, dist_zero_right]
        dsimp only [gK]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        linarith
      have hK : ContinuousOn (fun p : ℝ × ℝ ↦ kernelProdRe (gK p))
          (Set.Icc (0 : ℝ) a ×ˢ Set.Icc (-A) A) :=
        continuousOn_kernelProdRe.comp hgK_cont.continuousOn hgK_maps
      have hH_cont : Continuous (fun p : ℝ × ℝ ↦ H_e a e p.1 p.2) := by
        unfold H_e
        exact (((continuous_const.sub continuous_fst).sub
          ((continuous_const.mul continuous_fst).mul
            ((continuous_const.sub (Real.continuous_cos.comp
              (continuous_const.mul continuous_snd))).div_const e))).max continuous_const)
      have hrest : ContinuousOn (fun p : ℝ × ℝ ↦ (1 - p.1) * p.1 * H_e a e p.1 p.2)
          (Set.Icc (0 : ℝ) a ×ˢ Set.Icc (-A) A) :=
        (((continuous_const.sub continuous_fst).mul continuous_fst).mul hH_cont).continuousOn
      exact hrest.mul hK
    have hF_int_on : IntegrableOn F (Set.Ioc (0 : ℝ) a ×ˢ Set.Ioc (-A) A) :=
      (hF_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    have hF_int : Integrable F ((volume.restrict (Set.Ioc (0 : ℝ) a)).prod (volume.restrict (Set.Ioc (-A) A))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact hF_int_on
    have hproj := hF_int.integral_prod_left
    refine hproj.congr (Filter.Eventually.of_forall fun r ↦ ?_)
    dsimp only [F, gK]
    simp_rw [mul_assoc]
    rw [intervalIntegral.integral_of_le (by linarith : -A ≤ A), ← MeasureTheory.integral_const_mul,
      ← MeasureTheory.integral_const_mul]
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha0.le]
  have hsum := (hhalf_int 1).add (hhalf_int (-1))
  refine hsum.congr_fun (fun r _ ↦ ?_) measurableSet_Ioc
  simp only [Pi.add_apply, Phi_e, one_mul, neg_one_mul,
    show -(Real.pi / 2) = -Real.pi / 2 by ring, A,
    show -(Real.pi / (2 * Real.sqrt e)) = -Real.pi / (2 * Real.sqrt e) by ring]
  ring

/-- Small-radii bound: on `0 < r < 2⁻³²`, both the polar integral and the `I(3/4)` tail are tiny. -/
lemma small_radii_bound {e : ℝ} (he0 : 0 < e) (he : e ≤ (2 : ℝ)⁻¹ ^ (256 : ℕ)) :
    let d : ℝ := (2 : ℝ)⁻¹ ^ (32 : ℕ)
    |(1 / Real.pi) * ∫ r in (0 : ℝ)..d, (1 - r) * r * Phi_e (3 / 4) e r| ≤ (2 : ℝ)⁻¹ ^ (19 : ℕ) ∧
    |(384 * Real.sqrt 2 / Real.pi) * ∫ r in (0 : ℝ)..d, integrandI (3 / 4) r| ≤ (2 : ℝ)⁻¹ ^ (38 : ℕ) := by
  intro d
  have hd_pos : 0 < d := by positivity
  have hd_lt : d < 3 / 4 := by norm_num [d]
  have he_le_half : e ≤ 1 / 2 := le_trans he (by norm_num)
  have hsqe_pos : 0 < Real.sqrt e := Real.sqrt_pos.mpr he0
  have hM0_sq : radialKernelGReal (3 / 4) ^ 2 ≤ (2 : ℝ) ^ (26 : ℕ) := by
    rw [radialKernelGReal_three_quarters]; norm_num
  have hPhi_bound : ∀ r ∈ Set.Ioc (0 : ℝ) d,
      |(1 - r) * r * Phi_e (3 / 4) e r| ≤ (2 : ℝ) ^ (28 : ℕ) * Real.pi * Real.sqrt r := by
    intro r ⟨hr0, hrd⟩
    have hra : r ≤ 3 / 4 := hrd.trans hd_lt.le
    let A : ℝ := Real.pi / (2 * Real.sqrt e)
    have hA_pos : 0 < A := by positivity
    let B : ℝ := Real.pi / Real.sqrt r
    have hB_pos : 0 < B := by positivity
    have hhalf_bound : ∀ (σ : ℝ),
        |∫ u in (-A)..A, H_e (3 / 4) e r u *
          kernelProdRe ((r : ℂ) * Complex.exp (((σ * (Real.pi / 2) + Real.sqrt e * u : ℝ) : ℂ) * Complex.I))| ≤
        (2 : ℝ) ^ (27 : ℕ) * Real.pi / Real.sqrt r := by
      intro σ
      have hdom : ∀ u ∈ Set.Ioc (-A) A,
          |H_e (3 / 4) e r u *
            kernelProdRe ((r : ℂ) * Complex.exp (((σ * (Real.pi / 2) + Real.sqrt e * u : ℝ) : ℂ) * Complex.I))| ≤
          (Set.Icc (-B) B).indicator (fun _ ↦ ((2 : ℝ) ^ (26 : ℕ))) u := by
        intro u ⟨hu1, hu2⟩
        have htu : |Real.sqrt e * u| ≤ Real.pi / 2 := by
          rw [abs_mul, abs_of_pos hsqe_pos]
          have hu_abs : |u| ≤ A := abs_le.mpr ⟨hu1.le, hu2⟩
          calc Real.sqrt e * |u| ≤ Real.sqrt e * (Real.pi / (2 * Real.sqrt e)) :=
                mul_le_mul_of_nonneg_left hu_abs hsqe_pos.le
            _ = Real.pi / 2 := by field_simp [hsqe_pos.ne']
        by_cases huB : u ∈ Set.Icc (-B) B
        · rw [Set.indicator_of_mem huB, abs_mul]
          have hH0 : 0 ≤ H_e (3 / 4) e r u := le_max_right _ _
          have hH1 : H_e (3 / 4) e r u ≤ 1 := by
            unfold H_e
            refine max_le ?_ (by norm_num)
            have h1c : 0 ≤ 1 - Real.cos (Real.sqrt e * u) := sub_nonneg.mpr (Real.cos_le_one _)
            have h1e : 0 ≤ 1 - e := by linarith
            have hterm : 0 ≤ (1 - e) * r * ((1 - Real.cos (Real.sqrt e * u)) / e) := by positivity
            linarith
          have hnorm_z : ‖(r : ℂ) * Complex.exp (((σ * (Real.pi / 2) + Real.sqrt e * u : ℝ) : ℂ) * Complex.I)‖ ≤ 3 / 4 := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0,
              Complex.norm_exp_ofReal_mul_I, mul_one]
            exact hra
          have hF := (abs_kernelProdRe_le (a := 3 / 4) (by norm_num) hnorm_z).trans hM0_sq
          rw [abs_of_nonneg hH0]
          calc H_e (3 / 4) e r u * |kernelProdRe _| ≤ 1 * (2 : ℝ) ^ (26 : ℕ) :=
                mul_le_mul hH1 hF (abs_nonneg _) zero_le_one
            _ = (2 : ℝ) ^ (26 : ℕ) := one_mul _
        · rw [Set.indicator_of_notMem huB]
          have hB_lt : B < |u| := by
            by_contra hle; push Not at hle
            exact huB (abs_le.mp hle)
          have hH_zero : H_e (3 / 4) e r u = 0 := by
            unfold H_e
            apply max_eq_right
            have hcos := two_sq_div_pi_sq_le_one_sub_cos htu
            have hdiv : 2 * u ^ 2 / Real.pi ^ 2 ≤ (1 - Real.cos (Real.sqrt e * u)) / e := by
              rw [le_div_iff₀ he0]
              have hsq : (Real.sqrt e * u) ^ 2 = e * u ^ 2 := by rw [mul_pow, Real.sq_sqrt he0.le]
              rw [hsq] at hcos
              linarith [show 2 * (e * u ^ 2) / Real.pi ^ 2 = 2 * u ^ 2 / Real.pi ^ 2 * e by ring]
            have h1e : (1 : ℝ) / 2 ≤ 1 - e := by linarith
            have hu2_gt : Real.pi ^ 2 / r ≤ u ^ 2 := by
              have hsqB : B ^ 2 ≤ |u| ^ 2 := by nlinarith
              rw [sq_abs] at hsqB
              have : B ^ 2 = Real.pi ^ 2 / r := by simp only [B, div_pow, Real.sq_sqrt hr0.le]
              linarith
            have hterm : 1 ≤ (1 - e) * r * ((1 - Real.cos (Real.sqrt e * u)) / e) := by
              calc (1 : ℝ) = (1 / 2) * r * (2 * (Real.pi ^ 2 / r) / Real.pi ^ 2) := by
                    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
                    field_simp [hr0.ne', hpi]
                _ ≤ (1 / 2) * r * (2 * u ^ 2 / Real.pi ^ 2) := by gcongr
                _ ≤ (1 - e) * r * ((1 - Real.cos (Real.sqrt e * u)) / e) := by
                    gcongr
            linarith
          simp [hH_zero]
      have hcont_f : Continuous (fun u : ℝ ↦ H_e (3 / 4) e r u *
          kernelProdRe ((r : ℂ) * Complex.exp (((σ * (Real.pi / 2) + Real.sqrt e * u : ℝ) : ℂ) * Complex.I))) := by
        have hK_cont : Continuous (fun u : ℝ ↦
            kernelProdRe ((r : ℂ) * Complex.exp (((σ * (Real.pi / 2) + Real.sqrt e * u : ℝ) : ℂ) * Complex.I))) :=
          (continuous_kernelProdRe_polar hr0.le (by linarith)).comp (by fun_prop)
        have hH_cont : Continuous (H_e (3 / 4) e r) := by unfold H_e; fun_prop
        exact hH_cont.mul hK_cont
      have hind_int : Integrable ((Set.Icc (-B) B).indicator (fun _ ↦ ((2 : ℝ) ^ (26 : ℕ)))) :=
        (integrableOn_const (measure_Icc_lt_top (a := -B) (b := B)).ne).integrable_indicator measurableSet_Icc
      rw [intervalIntegral.integral_of_le (by linarith : -A ≤ A)]
      calc
        |∫ u in Set.Ioc (-A) A, H_e (3 / 4) e r u * kernelProdRe _|
          ≤ ∫ u in Set.Ioc (-A) A, |H_e (3 / 4) e r u * kernelProdRe _| :=
            MeasureTheory.abs_integral_le_integral_abs
        _ ≤ ∫ u in Set.Ioc (-A) A, (Set.Icc (-B) B).indicator (fun _ ↦ ((2 : ℝ) ^ (26 : ℕ))) u :=
            MeasureTheory.setIntegral_mono_on
              (hcont_f.abs.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
              hind_int.integrableOn measurableSet_Ioc hdom
        _ ≤ ∫ u, (Set.Icc (-B) B).indicator (fun _ ↦ ((2 : ℝ) ^ (26 : ℕ))) u :=
            MeasureTheory.setIntegral_le_integral hind_int
              (Filter.Eventually.of_forall fun u ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) u)
        _ = (2 * B) * (2 : ℝ) ^ (26 : ℕ) := by
            rw [MeasureTheory.integral_indicator measurableSet_Icc, MeasureTheory.setIntegral_const,
              smul_eq_mul, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
            ring
        _ = (2 : ℝ) ^ (27 : ℕ) * Real.pi / Real.sqrt r := by simp only [B]; ring
    have hPhi_le : |Phi_e (3 / 4) e r| ≤ (2 : ℝ) ^ (28 : ℕ) * Real.pi / Real.sqrt r := by
      have h1 := hhalf_bound 1
      have h2 := hhalf_bound (-1)
      simp only [A, show -(Real.pi / (2 * Real.sqrt e)) = -Real.pi / (2 * Real.sqrt e) by ring,
        one_mul, neg_one_mul, show -(Real.pi / 2) = -Real.pi / 2 by ring] at h1 h2
      unfold Phi_e
      calc |_|
          ≤ _ + _ := abs_add_le _ _
        _ ≤ (2 : ℝ) ^ (27 : ℕ) * Real.pi / Real.sqrt r + (2 : ℝ) ^ (27 : ℕ) * Real.pi / Real.sqrt r :=
            add_le_add h1 h2
        _ = (2 : ℝ) ^ (28 : ℕ) * Real.pi / Real.sqrt r := by ring
    have h1r0 : 0 ≤ 1 - r := by linarith
    have h1r1 : 1 - r ≤ 1 := by linarith
    rw [abs_mul, abs_mul, abs_of_nonneg h1r0, abs_of_pos hr0]
    calc
      (1 - r) * r * |Phi_e (3 / 4) e r|
        ≤ 1 * r * ((2 : ℝ) ^ (28 : ℕ) * Real.pi / Real.sqrt r) := by gcongr
      _ = (2 : ℝ) ^ (28 : ℕ) * Real.pi * (r / Real.sqrt r) := by ring
      _ = (2 : ℝ) ^ (28 : ℕ) * Real.pi * Real.sqrt r := by rw [Real.div_sqrt]
  -- Exact integral ∫_0^d √r dr = (2/3) * d * √d
  have hint_sqrt : ∫ r in (0 : ℝ)..d, Real.sqrt r = (2 / 3) * d * Real.sqrt d := by
    let F : ℝ → ℝ := fun r ↦ (2 / 3) * r ^ ((3 : ℝ) / 2)
    have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) d, HasDerivAt F (Real.sqrt r) r := by
      intro r hr
      rw [Set.uIcc_of_le hd_pos.le] at hr
      by_cases hr0 : r = 0
      · subst hr0
        rw [Real.sqrt_zero]
        have hF0 : F 0 = 0 := by simp [F]
        rw [hasDerivAt_iff_tendsto_slope_zero]
        have hbound_s : ∀ s : ℝ, s ≠ 0 → ‖s⁻¹ * (F (0 + s) - F 0)‖ ≤ (2 / 3) * Real.sqrt |s| := by
          intro s hs
          rw [zero_add, hF0, sub_zero, Real.norm_eq_abs, abs_mul, abs_inv]
          simp only [F]
          rcases lt_or_gt_of_ne hs with hlt | hgt
          · rw [Real.rpow_def_of_neg hlt]
            have hcos : |Real.cos (Real.pi * (3 / 2))| ≤ 1 := Real.abs_cos_le_one _
            rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3),
              abs_of_pos (Real.exp_pos _)]
            have hexp : Real.exp (Real.log s * (3 / 2)) = |s| * Real.sqrt |s| := by
              rw [show Real.log s = Real.log |s| from (Real.log_abs s).symm,
                ← Real.rpow_def_of_pos (abs_pos.mpr hs),
                show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (abs_pos.mpr hs),
                Real.rpow_one, ← Real.sqrt_eq_rpow]
            rw [hexp, show (3 : ℝ) / 2 * Real.pi = Real.pi * (3 / 2) by ring]
            have h1 : |s|⁻¹ * ((2 / 3) * (|s| * Real.sqrt |s| * |Real.cos (Real.pi * (3 / 2))|)) ≤
                |s|⁻¹ * ((2 / 3) * (|s| * Real.sqrt |s| * 1)) := by gcongr
            calc _ ≤ |s|⁻¹ * ((2 / 3) * (|s| * Real.sqrt |s| * 1)) := h1
              _ = (2 / 3) * Real.sqrt |s| := by field_simp [(abs_pos.mpr hs).ne']
          · rw [abs_of_pos hgt, abs_of_nonneg (by positivity)]
            have hrp : s ^ ((3 : ℝ) / 2) = s * Real.sqrt s := by
              rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hgt,
                Real.rpow_one, ← Real.sqrt_eq_rpow]
            rw [hrp]
            have : s⁻¹ * (2 / 3 * (s * Real.sqrt s)) = 2 / 3 * Real.sqrt s := by
              field_simp [hgt.ne']
            linarith
        refine squeeze_zero_norm' (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs ↦ hbound_s s hs) ?_
        have hcont : Continuous (fun s : ℝ ↦ (2 / 3 : ℝ) * Real.sqrt |s|) := by fun_prop
        simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      · have hr_pos : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr0)
        have hd1 := (Real.hasDerivAt_rpow_const (p := (3 : ℝ) / 2) (Or.inl hr_pos.ne')).const_mul (2 / 3)
        convert hd1 using 1
        rw [show (3 : ℝ) / 2 - 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
        ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (Real.continuous_sqrt.intervalIntegrable 0 d)]
    simp only [F, Real.zero_rpow (by norm_num : (3 : ℝ) / 2 ≠ 0), mul_zero, sub_zero]
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hd_pos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
    ring
  have hd_sqrt : d * Real.sqrt d = (2 : ℝ)⁻¹ ^ (48 : ℕ) := by
    have hsqrt_d : Real.sqrt d = (2 : ℝ)⁻¹ ^ (16 : ℕ) := by
      rw [show d = ((2 : ℝ)⁻¹ ^ (16 : ℕ)) ^ 2 by simp only [d]; ring, Real.sqrt_sq (by positivity)]
    rw [hsqrt_d]; simp only [d]; ring
  refine ⟨?_, ?_⟩
  · have hPhi_int : IntervalIntegrable (fun r ↦ (1 - r) * r * Phi_e (3 / 4) e r) volume 0 d :=
      (intervalIntegrable_Phi_e (a := 3 / 4) (by norm_num) (by norm_num) he0).mono_set
        (Set.uIcc_subset_uIcc_left (by rw [Set.uIcc_of_le (by norm_num)]; exact ⟨hd_pos.le, hd_lt.le⟩))
    rw [abs_mul, abs_of_pos (one_div_pos.mpr Real.pi_pos)]
    have hle : |∫ r in (0 : ℝ)..d, (1 - r) * r * Phi_e (3 / 4) e r| ≤
        ∫ r in (0 : ℝ)..d, (2 : ℝ) ^ (28 : ℕ) * Real.pi * Real.sqrt r := by
      rw [intervalIntegral.integral_of_le hd_pos.le, intervalIntegral.integral_of_le hd_pos.le]
      refine MeasureTheory.abs_integral_le_integral_abs.trans ?_
      refine MeasureTheory.setIntegral_mono_on
        (hPhi_int.1.norm)
        ((Real.continuous_sqrt.const_mul _).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        measurableSet_Ioc hPhi_bound
    calc
      (1 / Real.pi) * |∫ r in (0 : ℝ)..d, (1 - r) * r * Phi_e (3 / 4) e r|
        ≤ (1 / Real.pi) * ∫ r in (0 : ℝ)..d, (2 : ℝ) ^ (28 : ℕ) * Real.pi * Real.sqrt r :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = (1 / Real.pi) * ((2 : ℝ) ^ (28 : ℕ) * Real.pi * ((2 / 3) * d * Real.sqrt d)) := by
          rw [intervalIntegral.integral_const_mul, hint_sqrt]
      _ = (2 / 3) * (2 : ℝ) ^ (28 : ℕ) * (d * Real.sqrt d) := by
          have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
          field_simp [hpi]
      _ = (2 / 3) * (2 : ℝ) ^ (28 : ℕ) * (2 : ℝ)⁻¹ ^ (48 : ℕ) := by rw [hd_sqrt]
      _ ≤ (2 : ℝ)⁻¹ ^ (19 : ℕ) := by norm_num
  · have hI_cont : Continuous (integrandI (3 / 4)) := by
      unfold integrandI polyQ
      apply Continuous.mul
      · fun_prop
      · exact Continuous.div (by fun_prop) (by fun_prop) (fun r ↦ by positivity)
    have hI_le : |∫ r in (0 : ℝ)..d, integrandI (3 / 4) r| ≤ ∫ r in (0 : ℝ)..d, Real.sqrt r := by
      rw [intervalIntegral.integral_of_le hd_pos.le, intervalIntegral.integral_of_le hd_pos.le]
      refine MeasureTheory.abs_integral_le_integral_abs.trans ?_
      refine MeasureTheory.setIntegral_mono_on
        (hI_cont.abs.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        (Real.continuous_sqrt.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        measurableSet_Ioc ?_
      intro r ⟨hr0, hrd⟩
      unfold integrandI
      have hr34 : r < 3 / 4 := hrd.trans_lt hd_lt
      have h1 : 0 ≤ 3 / 4 - r := by linarith
      have h2 : 0 ≤ 1 - r := by linarith
      have h1' : 3 / 4 - r ≤ 1 := by linarith
      have h2' : 1 - r ≤ 1 := by linarith
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
        abs_of_nonneg h1, abs_of_nonneg h2]
      have hsqrt_le : Real.sqrt (r * (3 / 4 - r)) ≤ Real.sqrt r :=
        Real.sqrt_le_sqrt (by nlinarith)
      have hq := abs_polyQ_div_le_one r
      calc Real.sqrt (r * (3 / 4 - r)) * (3 / 4 - r) * (1 - r) * |polyQ (r ^ 2) / (1 + r ^ 2) ^ 8|
          ≤ Real.sqrt r * 1 * 1 * 1 := by
            exact mul_le_mul
              (mul_le_mul
                (mul_le_mul hsqrt_le h1' h1 (Real.sqrt_nonneg _))
                h2' h2 (by positivity))
              hq (abs_nonneg _) (by positivity)
        _ = Real.sqrt r := by ring
    have hcoeff : 384 * Real.sqrt 2 / Real.pi ≤ 256 := by
      have hsq2 : Real.sqrt 2 ≤ 2 := by
        rw [Real.sqrt_le_iff]; norm_num
      have hpi3 : 3 < Real.pi := Real.pi_gt_three
      rw [div_le_iff₀ Real.pi_pos]
      nlinarith
    rw [abs_mul, abs_of_pos (by positivity)]
    calc
      (384 * Real.sqrt 2 / Real.pi) * |∫ r in (0 : ℝ)..d, integrandI (3 / 4) r|
        ≤ 256 * ((2 / 3) * d * Real.sqrt d) := by
          rw [← hint_sqrt]
          exact mul_le_mul hcoeff hI_le (abs_nonneg _) (by norm_num)
      _ = 256 * (2 / 3) * (2 : ℝ)⁻¹ ^ (48 : ℕ) := by rw [mul_assoc, hd_sqrt]; ring
      _ ≤ (2 : ℝ)⁻¹ ^ (38 : ℕ) := by norm_num

private lemma large_radii_H_diff {e r u U : ℝ} (he0 : 0 < e) (hr0 : 0 < r) (hra : r ≤ 3 / 4)
    (hU1 : 1 ≤ U) (hu1 : -U ≤ u) (hu2 : u ≤ U) :
    |H_e (3 / 4) e r u - H_0 (3 / 4) r u| ≤ e * U ^ 4 := by
  unfold H_e H_0
  have hlip : ∀ x y : ℝ, |max x 0 - max y 0| ≤ |x - y| := by
    intro x y
    rcases le_total x 0 with hx | hx <;> rcases le_total y 0 with hy | hy
    · rw [max_eq_right hx, max_eq_right hy, sub_self, abs_zero]; exact abs_nonneg _
    · rw [max_eq_right hx, max_eq_left hy, zero_sub, abs_neg, abs_of_nonneg hy]
      rw [abs_of_nonpos (by linarith)]; linarith
    · rw [max_eq_left hx, max_eq_right hy, sub_zero, abs_of_nonneg hx]
      rw [abs_of_nonneg (by linarith)]; linarith
    · rw [max_eq_left hx, max_eq_left hy]
  refine (hlip _ _).trans ?_
  have hcos_hi := one_sub_cos_le_sq_div_two (Real.sqrt e * u)
  have hcos_lo := sq_div_two_sub_quartic_le_one_sub_cos (Real.sqrt e * u)
  have hsq : (Real.sqrt e * u) ^ 2 = e * u ^ 2 := by rw [mul_pow, Real.sq_sqrt he0.le]
  have hquad : (Real.sqrt e * u) ^ 4 = e ^ 2 * u ^ 4 := by
    calc (Real.sqrt e * u) ^ 4 = ((Real.sqrt e * u) ^ 2) ^ 2 := by ring
      _ = (e * u ^ 2) ^ 2 := by rw [hsq]
      _ = e ^ 2 * u ^ 4 := by ring
  rw [hsq] at hcos_hi hcos_lo
  rw [hquad] at hcos_lo
  have hdiv_hi : (1 - Real.cos (Real.sqrt e * u)) / e ≤ u ^ 2 / 2 := by
    rw [div_le_iff₀ he0]; linarith
  have hdiv_lo : u ^ 2 / 2 - e * u ^ 4 / 24 ≤ (1 - Real.cos (Real.sqrt e * u)) / e := by
    rw [le_div_iff₀ he0]; linarith
  have hdiff_eq : (3 / 4 - r - (1 - e) * r * ((1 - Real.cos (Real.sqrt e * u)) / e)) -
      (3 / 4 - r - r * u ^ 2 / 2) =
      r * (u ^ 2 / 2 - (1 - Real.cos (Real.sqrt e * u)) / e) +
      r * (1 - Real.cos (Real.sqrt e * u)) := by
    have he_ne : e ≠ 0 := he0.ne'
    field_simp [he_ne]; ring
  rw [hdiff_eq]
  have h1 : 0 ≤ r * (u ^ 2 / 2 - (1 - Real.cos (Real.sqrt e * u)) / e) :=
    mul_nonneg hr0.le (by linarith)
  have h2 : 0 ≤ r * (1 - Real.cos (Real.sqrt e * u)) :=
    mul_nonneg hr0.le (sub_nonneg.mpr (Real.cos_le_one _))
  rw [abs_of_nonneg (add_nonneg h1 h2)]
  have hu2_le : u ^ 2 ≤ U ^ 2 := by nlinarith [hu1, hu2]
  have hu4_le : u ^ 4 ≤ U ^ 4 := by
    have : u ^ 4 = (u ^ 2) ^ 2 := by ring
    have : U ^ 4 = (U ^ 2) ^ 2 := by ring
    nlinarith [sq_nonneg u, sq_nonneg U]
  have hU2_le : U ^ 2 ≤ U ^ 4 := by
    have : 1 ≤ U ^ 2 := by nlinarith
    have : U ^ 4 = U ^ 2 * U ^ 2 := by ring
    nlinarith [sq_nonneg U]
  calc
    r * (u ^ 2 / 2 - (1 - Real.cos (Real.sqrt e * u)) / e) + r * (1 - Real.cos (Real.sqrt e * u))
      ≤ 1 * (e * u ^ 4 / 24) + 1 * (e * u ^ 2 / 2) := by
        have hA1 : r * (u ^ 2 / 2 - (1 - Real.cos (Real.sqrt e * u)) / e) ≤ 1 * (e * u ^ 4 / 24) :=
          mul_le_mul (by linarith) (by linarith) (by linarith) zero_le_one
        have hA2 : r * (1 - Real.cos (Real.sqrt e * u)) ≤ 1 * (e * u ^ 2 / 2) :=
          mul_le_mul (by linarith) hcos_hi (sub_nonneg.mpr (Real.cos_le_one _)) zero_le_one
        linarith
    _ ≤ e * U ^ 4 / 24 + e * U ^ 4 / 2 := by
        have hB1 : e * u ^ 4 ≤ e * U ^ 4 := mul_le_mul_of_nonneg_left hu4_le he0.le
        have hB2 : e * u ^ 2 ≤ e * U ^ 4 := mul_le_mul_of_nonneg_left (hu2_le.trans hU2_le) he0.le
        linarith
    _ ≤ e * U ^ 4 := by
        have : 0 ≤ e * U ^ 4 := by positivity
        linarith

private lemma large_radii_half_diff {e r σ : ℝ} (he0 : 0 < e) (he : e ≤ (2 : ℝ)⁻¹ ^ (256 : ℕ))
    (hrd : (2 : ℝ)⁻¹ ^ (32 : ℕ) ≤ r) (hra : r ≤ 3 / 4) (hσ : σ = 1 ∨ σ = -1) :
    let U : ℝ := (2 : ℝ) ^ (18 : ℕ)
    let A : ℝ := Real.pi / (2 * Real.sqrt e)
    |(∫ u in (-A)..A, H_e (3 / 4) e r u *
        kernelProdRe ((r : ℂ) * Complex.exp (((σ * (Real.pi / 2) + Real.sqrt e * u : ℝ) : ℂ) * Complex.I))) -
     (∫ u in (-U)..U, H_0 (3 / 4) r u * kernelProdRe ((σ : ℂ) * ((r : ℂ) * Complex.I)))| ≤
    2 * U * ((2 : ℝ) ^ (26 : ℕ) * e * U ^ 4 + (2 : ℝ) ^ (31 : ℕ) * Real.sqrt e * U) := by
  intro U A
  let d : ℝ := (2 : ℝ)⁻¹ ^ (32 : ℕ)
  have hd_pos : 0 < d := by positivity
  have hr0 : 0 < r := hd_pos.trans_le hrd
  have he_le_half : e ≤ 1 / 2 := le_trans he (by norm_num)
  have hsqe_pos : 0 < Real.sqrt e := Real.sqrt_pos.mpr he0
  have hsqe_le : Real.sqrt e ≤ (2 : ℝ)⁻¹ ^ (128 : ℕ) := by
    rw [show (2 : ℝ)⁻¹ ^ (128 : ℕ) = Real.sqrt ((2 : ℝ)⁻¹ ^ (256 : ℕ)) by
      rw [show (2 : ℝ)⁻¹ ^ (256 : ℕ) = ((2 : ℝ)⁻¹ ^ (128 : ℕ)) ^ 2 by ring, Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt he
  have hU_pos : 0 < U := by positivity
  have hU_le_A : U ≤ A := by
    simp only [U, A]
    rw [le_div_iff₀ (by positivity)]
    have hpi3 : 3 < Real.pi := Real.pi_gt_three
    calc (2 : ℝ) ^ (18 : ℕ) * (2 * Real.sqrt e)
        ≤ (2 : ℝ) ^ (18 : ℕ) * (2 * (2 : ℝ)⁻¹ ^ (128 : ℕ)) := by gcongr
      _ ≤ 3 := by norm_num
      _ ≤ Real.pi := hpi3.le
  have hM0_sq : radialKernelGReal (3 / 4) ^ 2 ≤ (2 : ℝ) ^ (26 : ℕ) := by
    rw [radialKernelGReal_three_quarters]; norm_num
  have hM0M1 : 2 * (3 / 4 : ℝ) * radialKernelGReal (3 / 4) * radialKernelG'Real (3 / 4) ≤ (2 : ℝ) ^ (31 : ℕ) := by
    rw [radialKernelGReal_three_quarters, radialKernelG'Real_three_quarters]; norm_num
  have hHe_zero_tail : ∀ u : ℝ, U ≤ |u| → |u| ≤ A → H_e (3 / 4) e r u = 0 := by
    intro u huU huA
    unfold H_e
    apply max_eq_right
    have htu : |Real.sqrt e * u| ≤ Real.pi / 2 := by
      rw [abs_mul, abs_of_pos hsqe_pos]
      calc Real.sqrt e * |u| ≤ Real.sqrt e * A := mul_le_mul_of_nonneg_left huA hsqe_pos.le
        _ = Real.pi / 2 := by simp only [A]; field_simp [hsqe_pos.ne']
    have hcos := two_sq_div_pi_sq_le_one_sub_cos htu
    have hdiv : 2 * u ^ 2 / Real.pi ^ 2 ≤ (1 - Real.cos (Real.sqrt e * u)) / e := by
      rw [le_div_iff₀ he0]
      have hsq : (Real.sqrt e * u) ^ 2 = e * u ^ 2 := by rw [mul_pow, Real.sq_sqrt he0.le]
      rw [hsq] at hcos
      linarith [show 2 * (e * u ^ 2) / Real.pi ^ 2 = 2 * u ^ 2 / Real.pi ^ 2 * e by ring]
    have h1e : (1 : ℝ) / 2 ≤ 1 - e := by linarith
    have hu2 : U ^ 2 ≤ u ^ 2 := by
      have : U ^ 2 ≤ |u| ^ 2 := by nlinarith
      rwa [sq_abs] at this
    have hpi_sq : Real.pi ^ 2 < 16 := by
      have hpi4 : Real.pi < 4 := Real.pi_lt_four
      nlinarith [Real.pi_pos]
    have hdU : d * U ^ 2 = 16 := by norm_num [d, U]
    have hfrac_le : 2 * U ^ 2 / Real.pi ^ 2 ≤ (1 - Real.cos (Real.sqrt e * u)) / e :=
      (div_le_div_of_nonneg_right (by linarith) (sq_nonneg Real.pi)).trans hdiv
    have hterm : 1 ≤ (1 - e) * r * ((1 - Real.cos (Real.sqrt e * u)) / e) := by
      calc (1 : ℝ) ≤ (1 / 2) * d * (2 * U ^ 2 / 16) := by
            have : (1 / 2) * d * (2 * U ^ 2 / 16) = (d * U ^ 2) / 16 := by ring
            rw [this, hdU]; norm_num
        _ ≤ (1 / 2) * d * (2 * U ^ 2 / Real.pi ^ 2) := by gcongr
        _ ≤ (1 - e) * r * ((1 - Real.cos (Real.sqrt e * u)) / e) :=
            mul_le_mul (mul_le_mul h1e hrd hd_pos.le (by linarith)) hfrac_le
              (by positivity) (by positivity)
    linarith
  let f₁ : ℝ → ℝ := fun u ↦ H_e (3 / 4) e r u *
    kernelProdRe ((r : ℂ) * Complex.exp (((σ * (Real.pi / 2) + Real.sqrt e * u : ℝ) : ℂ) * Complex.I))
  let f₀ : ℝ → ℝ := fun u ↦ H_0 (3 / 4) r u * kernelProdRe ((σ : ℂ) * ((r : ℂ) * Complex.I))
  have hf₁_cont : Continuous f₁ := by
    have hK_cont : Continuous (fun u : ℝ ↦
        kernelProdRe ((r : ℂ) * Complex.exp (((σ * (Real.pi / 2) + Real.sqrt e * u : ℝ) : ℂ) * Complex.I))) :=
      (continuous_kernelProdRe_polar hr0.le (by linarith)).comp (by fun_prop)
    have hH_cont : Continuous (H_e (3 / 4) e r) := by unfold H_e; fun_prop
    exact hH_cont.mul hK_cont
  have hf₀_cont : Continuous f₀ := by unfold f₀ H_0; fun_prop
  have hshrink : ∫ u in (-A)..A, f₁ u = ∫ u in (-U)..U, f₁ u := by
    have hsplit : ∫ u in (-A)..A, f₁ u =
        (∫ u in (-A)..(-U), f₁ u) + (∫ u in (-U)..U, f₁ u) + (∫ u in U..A, f₁ u) := by
      rw [intervalIntegral.integral_add_adjacent_intervals
        (hf₁_cont.intervalIntegrable (-A) (-U)) (hf₁_cont.intervalIntegrable (-U) U),
        intervalIntegral.integral_add_adjacent_intervals
        (hf₁_cont.intervalIntegrable (-A) U) (hf₁_cont.intervalIntegrable U A)]
    have hl : ∫ u in (-A)..(-U), f₁ u = 0 := by
      have h0 : Set.EqOn f₁ (fun _ ↦ (0 : ℝ)) (Set.uIcc (-A) (-U)) := by
        intro u hu
        rw [Set.uIcc_of_le (by linarith)] at hu
        have habs : |u| = -u := abs_of_nonpos (by linarith [hu.2])
        simp only [f₁, hHe_zero_tail u (by rw [habs]; linarith [hu.2]) (by rw [habs]; linarith [hu.1]), zero_mul]
      rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]
    have hr' : ∫ u in U..A, f₁ u = 0 := by
      have h0 : Set.EqOn f₁ (fun _ ↦ (0 : ℝ)) (Set.uIcc U A) := by
        intro u hu
        rw [Set.uIcc_of_le hU_le_A] at hu
        have habs : |u| = u := abs_of_nonneg (hU_pos.le.trans hu.1)
        simp only [f₁, hHe_zero_tail u (by rw [habs]; exact hu.1) (by rw [habs]; exact hu.2), zero_mul]
      rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]
    rw [hsplit, hl, hr', zero_add, add_zero]
  change |(∫ u in (-A)..A, f₁ u) - (∫ u in (-U)..U, f₀ u)| ≤ _
  rw [hshrink, ← intervalIntegral.integral_sub (hf₁_cont.intervalIntegrable (-U) U)
    (hf₀_cont.intervalIntegrable (-U) U)]
  have hdiff_pt : ∀ u ∈ Set.Icc (-U) U,
      |f₁ u - f₀ u| ≤ (2 : ℝ) ^ (26 : ℕ) * e * U ^ 4 + (2 : ℝ) ^ (31 : ℕ) * Real.sqrt e * U := by
    intro u ⟨hu1, hu2⟩
    have hu_abs : |u| ≤ U := abs_le.mpr ⟨hu1, hu2⟩
    have hH_diff : |H_e (3 / 4) e r u - H_0 (3 / 4) r u| ≤ e * U ^ 4 :=
      large_radii_H_diff he0 hr0 hra (by norm_num [U]) hu1 hu2
    have hF_diff : |kernelProdRe ((r : ℂ) * Complex.exp (((σ * (Real.pi / 2) + Real.sqrt e * u : ℝ) : ℂ) * Complex.I)) -
        kernelProdRe ((σ : ℂ) * ((r : ℂ) * Complex.I))| ≤ (2 : ℝ) ^ (31 : ℕ) * Real.sqrt e * U := by
      have hexp_sig : (r : ℂ) * Complex.exp (((σ * (Real.pi / 2) : ℝ) : ℂ) * Complex.I) =
          (σ : ℂ) * ((r : ℂ) * Complex.I) := by
        rcases hσ with rfl | rfl
        · rw [one_mul, Complex.ofReal_one, one_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
            Complex.exp_pi_div_two_mul_I]
        · rw [neg_one_mul, Complex.ofReal_neg, neg_mul, Complex.exp_neg,
            Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I,
            inv_I, Complex.ofReal_neg, Complex.ofReal_one]
          ring
      rw [← hexp_sig]
      have hlip := abs_kernelProdRe_polar_sub_le (a := 3 / 4) (by norm_num) hr0.le hra
        (σ * (Real.pi / 2) + Real.sqrt e * u) (σ * (Real.pi / 2))
      have hsub : |(σ * (Real.pi / 2) + Real.sqrt e * u) - σ * (Real.pi / 2)| ≤ Real.sqrt e * U := by
        rw [show (σ * (Real.pi / 2) + Real.sqrt e * u) - σ * (Real.pi / 2) = Real.sqrt e * u by ring,
          abs_mul, abs_of_pos hsqe_pos]
        exact mul_le_mul_of_nonneg_left hu_abs hsqe_pos.le
      have hcoeff_r : 2 * r * radialKernelGReal (3 / 4) * radialKernelG'Real (3 / 4) ≤ (2 : ℝ) ^ (31 : ℕ) := by
        have hM_nonneg : 0 ≤ radialKernelGReal (3 / 4) * radialKernelG'Real (3 / 4) := by
          rw [radialKernelGReal_three_quarters, radialKernelG'Real_three_quarters]; norm_num
        have h34r : 0 ≤ 3 / 4 - r := by linarith
        have hdiff_nn : 0 ≤ 2 * (3 / 4 - r) * (radialKernelGReal (3 / 4) * radialKernelG'Real (3 / 4)) := by
          positivity
        calc 2 * r * radialKernelGReal (3 / 4) * radialKernelG'Real (3 / 4)
            ≤ 2 * (3 / 4) * radialKernelGReal (3 / 4) * radialKernelG'Real (3 / 4) := by linarith
          _ ≤ (2 : ℝ) ^ (31 : ℕ) := hM0M1
      calc
        _ ≤ 2 * r * radialKernelGReal (3 / 4) * radialKernelG'Real (3 / 4) *
            |(σ * (Real.pi / 2) + Real.sqrt e * u) - σ * (Real.pi / 2)| := hlip
        _ ≤ (2 : ℝ) ^ (31 : ℕ) * (Real.sqrt e * U) :=
            mul_le_mul hcoeff_r hsub (abs_nonneg _) (by positivity)
        _ = (2 : ℝ) ^ (31 : ℕ) * Real.sqrt e * U := by ring
    have hF_bd : |kernelProdRe ((r : ℂ) * Complex.exp (((σ * (Real.pi / 2) + Real.sqrt e * u : ℝ) : ℂ) * Complex.I))| ≤
        (2 : ℝ) ^ (26 : ℕ) := by
      refine (abs_kernelProdRe_le (a := 3 / 4) (by norm_num) ?_).trans hM0_sq
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0,
        Complex.norm_exp_ofReal_mul_I, mul_one]; exact hra
    have hH0_bd : |H_0 (3 / 4) r u| ≤ 1 := by
      rw [abs_of_nonneg (le_max_right _ _)]
      unfold H_0
      have hru : 0 ≤ r * u ^ 2 / 2 := by positivity
      exact max_le (by linarith) (by norm_num)
    have hsplit : f₁ u - f₀ u =
        (H_e (3 / 4) e r u - H_0 (3 / 4) r u) *
          kernelProdRe ((r : ℂ) * Complex.exp (((σ * (Real.pi / 2) + Real.sqrt e * u : ℝ) : ℂ) * Complex.I)) +
        H_0 (3 / 4) r u *
          (kernelProdRe ((r : ℂ) * Complex.exp (((σ * (Real.pi / 2) + Real.sqrt e * u : ℝ) : ℂ) * Complex.I)) -
           kernelProdRe ((σ : ℂ) * ((r : ℂ) * Complex.I))) := by
      simp only [f₁, f₀]; ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    refine add_le_add ?_ ?_
    · calc |H_e (3 / 4) e r u - H_0 (3 / 4) r u| * |kernelProdRe _|
          ≤ (e * U ^ 4) * (2 : ℝ) ^ (26 : ℕ) := mul_le_mul hH_diff hF_bd (abs_nonneg _) (by positivity)
        _ = (2 : ℝ) ^ (26 : ℕ) * e * U ^ 4 := by ring
    · calc |H_0 (3 / 4) r u| * |kernelProdRe _ - kernelProdRe _|
          ≤ 1 * ((2 : ℝ) ^ (31 : ℕ) * Real.sqrt e * U) := mul_le_mul hH0_bd hF_diff (abs_nonneg _) zero_le_one
        _ = (2 : ℝ) ^ (31 : ℕ) * Real.sqrt e * U := one_mul _
  rw [intervalIntegral.integral_of_le (by linarith : -U ≤ U)]
  calc
    |∫ u in Set.Ioc (-U) U, (f₁ u - f₀ u)|
      ≤ ∫ u in Set.Ioc (-U) U, |f₁ u - f₀ u| := MeasureTheory.abs_integral_le_integral_abs
    _ ≤ ∫ _ in Set.Ioc (-U) U, ((2 : ℝ) ^ (26 : ℕ) * e * U ^ 4 + (2 : ℝ) ^ (31 : ℕ) * Real.sqrt e * U) :=
        MeasureTheory.setIntegral_mono_on
          ((hf₁_cont.sub hf₀_cont).abs.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
          (integrableOn_const (measure_Ioc_lt_top (a := -U) (b := U)).ne)
          measurableSet_Ioc (fun u hu ↦ hdiff_pt u (Set.Ioc_subset_Icc_self hu))
    _ = 2 * U * ((2 : ℝ) ^ (26 : ℕ) * e * U ^ 4 + (2 : ℝ) ^ (31 : ℕ) * Real.sqrt e * U) := by
        rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
          ENNReal.toReal_ofReal (by linarith)]
        ring

private lemma large_radii_pointwise_bound {e r : ℝ} (he0 : 0 < e) (he : e ≤ (2 : ℝ)⁻¹ ^ (256 : ℕ))
    (hrd : (2 : ℝ)⁻¹ ^ (32 : ℕ) ≤ r) (hra : r ≤ 3 / 4) :
    let U : ℝ := (2 : ℝ) ^ (18 : ℕ)
    |(1 - r) * r * Phi_e (3 / 4) e r - 384 * Real.sqrt 2 * integrandI (3 / 4) r| ≤
      4 * U * ((2 : ℝ) ^ (26 : ℕ) * e * U ^ 4 + (2 : ℝ) ^ (31 : ℕ) * Real.sqrt e * U) := by
  intro U
  let d : ℝ := (2 : ℝ)⁻¹ ^ (32 : ℕ)
  have hd_pos : 0 < d := by positivity
  have hr0 : 0 < r := hd_pos.trans_le hrd
  have hU_pos : 0 < U := by positivity
  have hU_ge_u0 : Real.sqrt (2 * (3 / 4 - r) / r) ≤ U := by
    rw [Real.sqrt_le_iff]
    refine ⟨hU_pos.le, ?_⟩
    rw [div_le_iff₀ hr0]
    have h1 : 2 * (3 / 4 - r) ≤ 2 := by linarith
    have h2 : (2 : ℝ) ≤ d * U ^ 2 := by norm_num [d, U]
    calc 2 * (3 / 4 - r) ≤ 2 := h1
      _ ≤ d * U ^ 2 := h2
      _ ≤ r * U ^ 2 := by gcongr
      _ = U ^ 2 * r := by ring
  have hI_eq : 384 * Real.sqrt 2 * integrandI (3 / 4) r =
      (1 - r) * r *
        ((∫ u in (-U)..U, H_0 (3 / 4) r u * kernelProdRe ((r : ℂ) * Complex.I)) +
         (∫ u in (-U)..U, H_0 (3 / 4) r u * kernelProdRe (-((r : ℂ) * Complex.I)))) := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
      integral_H0_eq hr0 hra hU_ge_u0, (kernelProdRe_imaginary r).1, (kernelProdRe_imaginary r).2]
    unfold integrandI
    field_simp [hr0.ne']
    ring
  rw [hI_eq]
  have h1 := large_radii_half_diff he0 he hrd hra (Or.inl rfl)
  have h2 := large_radii_half_diff he0 he hrd hra (Or.inr rfl)
  dsimp only at h1 h2
  simp only [show -(Real.pi / (2 * Real.sqrt e)) = -Real.pi / (2 * Real.sqrt e) by ring,
    one_mul, neg_one_mul, show -(Real.pi / 2) = -Real.pi / 2 by ring,
    Complex.ofReal_one, Complex.ofReal_neg] at h1 h2
  have h1r_bd : |(1 - r) * r| ≤ 1 := by
    rw [abs_of_nonneg (by nlinarith)]; nlinarith
  set I_p1 : ℝ := ∫ u in (-Real.pi / (2 * Real.sqrt e))..(Real.pi / (2 * Real.sqrt e)),
    H_e (3 / 4) e r u * kernelProdRe ((r : ℂ) * Complex.exp (((Real.pi / 2 + Real.sqrt e * u : ℝ) : ℂ) * Complex.I))
  set I_m1 : ℝ := ∫ u in (-Real.pi / (2 * Real.sqrt e))..(Real.pi / (2 * Real.sqrt e)),
    H_e (3 / 4) e r u * kernelProdRe ((r : ℂ) * Complex.exp (((-Real.pi / 2 + Real.sqrt e * u : ℝ) : ℂ) * Complex.I))
  set J_p1 : ℝ := ∫ u in (-U)..U, H_0 (3 / 4) r u * kernelProdRe ((r : ℂ) * Complex.I)
  set J_m1 : ℝ := ∫ u in (-U)..U, H_0 (3 / 4) r u * kernelProdRe (-((r : ℂ) * Complex.I))
  have hfact : (1 - r) * r * Phi_e (3 / 4) e r - (1 - r) * r * (J_p1 + J_m1) =
      ((1 - r) * r) * ((I_p1 - J_p1) + (I_m1 - J_m1)) := by
    unfold Phi_e; ring
  rw [hfact, abs_mul]
  calc
    |(1 - r) * r| * |(I_p1 - J_p1) + (I_m1 - J_m1)|
      ≤ 1 * (2 * U * ((2 : ℝ) ^ (26 : ℕ) * e * U ^ 4 + (2 : ℝ) ^ (31 : ℕ) * Real.sqrt e * U) +
             2 * U * ((2 : ℝ) ^ (26 : ℕ) * e * U ^ 4 + (2 : ℝ) ^ (31 : ℕ) * Real.sqrt e * U)) :=
        mul_le_mul h1r_bd ((abs_add_le _ _).trans (add_le_add h1 h2)) (abs_nonneg _) zero_le_one
    _ = 4 * U * ((2 : ℝ) ^ (26 : ℕ) * e * U ^ 4 + (2 : ℝ) ^ (31 : ℕ) * Real.sqrt e * U) := by ring

/-- Large-radii comparison: on `2⁻³² ≤ r ≤ 3/4`, `Phi_e` matches `H_0 * (F(ir)+F(-ir))` up to `2⁻⁵⁸`. -/
lemma large_radii_bound {e : ℝ} (he0 : 0 < e) (he : e ≤ (2 : ℝ)⁻¹ ^ (256 : ℕ)) :
    let d : ℝ := (2 : ℝ)⁻¹ ^ (32 : ℕ)
    |(1 / Real.pi) * (∫ r in d..(3 / 4 : ℝ), (1 - r) * r * Phi_e (3 / 4) e r) -
      (384 * Real.sqrt 2 / Real.pi) * (∫ r in d..(3 / 4 : ℝ), integrandI (3 / 4) r)| ≤
      (2 : ℝ)⁻¹ ^ (58 : ℕ) := by
  intro d
  have hd_pos : 0 < d := by positivity
  have hd_le : d ≤ 3 / 4 := by norm_num [d]
  have hsqe_le : Real.sqrt e ≤ (2 : ℝ)⁻¹ ^ (128 : ℕ) := by
    rw [show (2 : ℝ)⁻¹ ^ (128 : ℕ) = Real.sqrt ((2 : ℝ)⁻¹ ^ (256 : ℕ)) by
      rw [show (2 : ℝ)⁻¹ ^ (256 : ℕ) = ((2 : ℝ)⁻¹ ^ (128 : ℕ)) ^ 2 by ring, Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt he
  let U : ℝ := (2 : ℝ) ^ (18 : ℕ)
  have hPhi_int : IntervalIntegrable (fun r ↦ (1 - r) * r * Phi_e (3 / 4) e r) volume d (3 / 4) :=
    (intervalIntegrable_Phi_e (a := 3 / 4) (by norm_num) (by norm_num) he0).mono_set
      (Set.uIcc_subset_uIcc_right (by rw [Set.uIcc_of_le (by norm_num)]; exact ⟨hd_pos.le, hd_le⟩))
  have hI_cont : Continuous (integrandI (3 / 4)) := by
    unfold integrandI polyQ
    apply Continuous.mul
    · fun_prop
    · exact Continuous.div (by fun_prop) (by fun_prop) (fun r ↦ by positivity)
  have hI_int : IntervalIntegrable (fun r ↦ 384 * Real.sqrt 2 * integrandI (3 / 4) r) volume d (3 / 4) :=
    (hI_cont.const_mul _).intervalIntegrable d (3 / 4)
  have hrew : (1 / Real.pi) * (∫ r in d..(3 / 4 : ℝ), (1 - r) * r * Phi_e (3 / 4) e r) -
      (384 * Real.sqrt 2 / Real.pi) * (∫ r in d..(3 / 4 : ℝ), integrandI (3 / 4) r) =
      (1 / Real.pi) * ∫ r in d..(3 / 4 : ℝ), ((1 - r) * r * Phi_e (3 / 4) e r - 384 * Real.sqrt 2 * integrandI (3 / 4) r) := by
    rw [intervalIntegral.integral_sub hPhi_int hI_int, intervalIntegral.integral_const_mul]
    ring
  rw [hrew, abs_mul, abs_of_pos (one_div_pos.mpr Real.pi_pos)]
  have hint_le : |∫ r in d..(3 / 4 : ℝ), ((1 - r) * r * Phi_e (3 / 4) e r - 384 * Real.sqrt 2 * integrandI (3 / 4) r)| ≤
      (3 / 4 - d) * (4 * U * ((2 : ℝ) ^ (26 : ℕ) * e * U ^ 4 + (2 : ℝ) ^ (31 : ℕ) * Real.sqrt e * U)) := by
    rw [intervalIntegral.integral_of_le hd_le]
    calc
      |∫ r in Set.Ioc d (3 / 4), _|
        ≤ ∫ r in Set.Ioc d (3 / 4), |(1 - r) * r * Phi_e (3 / 4) e r - 384 * Real.sqrt 2 * integrandI (3 / 4) r| :=
          MeasureTheory.abs_integral_le_integral_abs
      _ ≤ ∫ _ in Set.Ioc d (3 / 4), (4 * U * ((2 : ℝ) ^ (26 : ℕ) * e * U ^ 4 + (2 : ℝ) ^ (31 : ℕ) * Real.sqrt e * U)) :=
          MeasureTheory.setIntegral_mono_on (hPhi_int.sub hI_int).1.norm
            (integrableOn_const (measure_Ioc_lt_top (a := d) (b := 3 / 4)).ne)
            measurableSet_Ioc (fun r hr ↦ large_radii_pointwise_bound he0 he hr.1.le hr.2)
      _ = (3 / 4 - d) * (4 * U * ((2 : ℝ) ^ (26 : ℕ) * e * U ^ 4 + (2 : ℝ) ^ (31 : ℕ) * Real.sqrt e * U)) := by
          rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
            ENNReal.toReal_ofReal (by linarith)]
  have hfac_le : (1 / Real.pi) * (3 / 4 - d) ≤ 1 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_one Real.pi_pos]
    linarith [Real.pi_gt_three]
  calc
    (1 / Real.pi) * |∫ r in d..(3 / 4 : ℝ), _|
      ≤ (1 / Real.pi) * ((3 / 4 - d) * (4 * U * ((2 : ℝ) ^ (26 : ℕ) * e * U ^ 4 + (2 : ℝ) ^ (31 : ℕ) * Real.sqrt e * U))) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = ((1 / Real.pi) * (3 / 4 - d)) * (4 * U * ((2 : ℝ) ^ (26 : ℕ) * e * U ^ 4 + (2 : ℝ) ^ (31 : ℕ) * Real.sqrt e * U)) := by ring
    _ ≤ 1 * (4 * U * ((2 : ℝ) ^ (26 : ℕ) * (2 : ℝ)⁻¹ ^ (256 : ℕ) * U ^ 4 +
          (2 : ℝ) ^ (31 : ℕ) * (2 : ℝ)⁻¹ ^ (128 : ℕ) * U)) := by
        gcongr
    _ ≤ (2 : ℝ)⁻¹ ^ (58 : ℕ) := by norm_num [U]

/-! ### Part 3: Quasi-convexity of `polyQ` and 96-cell witness certificate for `I(3/4) < -1/500` -/

/-- `polyQ` is quasi-convex on `[0, 9/16]`: on any subinterval `[sa, sb] ⊆ [0, 9/16]`,
`polyQ s ≤ max (polyQ sa) (polyQ sb)`. -/
lemma polyQ_le_max_endpoints {sa s sb : ℝ}
    (h0 : 0 ≤ sa) (h1 : sa ≤ s) (h2 : s ≤ sb) (h3 : sb ≤ 9 / 16) :
    polyQ s ≤ max (polyQ sa) (polyQ sb) := by
  have hderiv1 : ∀ x : ℝ, HasDerivAt polyQ (-45 + 420 * x - 630 * x ^ 2 + 180 * x ^ 3 - 5 * x ^ 4) x := by
    intro x
    have d1 := hasDerivAt_const x (1 : ℝ)
    have d2 := (hasDerivAt_id x).const_mul (45 : ℝ)
    have d3 := (hasDerivAt_pow 2 x).const_mul (210 : ℝ)
    have d4 := (hasDerivAt_pow 3 x).const_mul (210 : ℝ)
    have d5 := (hasDerivAt_pow 4 x).const_mul (45 : ℝ)
    have d6 := hasDerivAt_pow 5 x
    convert ((((d1.fun_sub d2).fun_add d3).fun_sub d4).fun_add d5).fun_sub d6 using 1
    · ext t; simp [polyQ]
    · norm_num; ring
  have hderiv2 : ∀ x : ℝ, HasDerivAt (deriv polyQ) (420 - 1260 * x + 540 * x ^ 2 - 20 * x ^ 3) x := by
    intro x
    have hfun : deriv polyQ = fun t : ℝ ↦ -45 + 420 * t - 630 * t ^ 2 + 180 * t ^ 3 - 5 * t ^ 4 := by
      ext t; exact (hderiv1 t).deriv
    rw [hfun]
    have d1 := hasDerivAt_const x (-45 : ℝ)
    have d2 := (hasDerivAt_id x).const_mul (420 : ℝ)
    have d3 := (hasDerivAt_pow 2 x).const_mul (630 : ℝ)
    have d4 := (hasDerivAt_pow 3 x).const_mul (180 : ℝ)
    have d5 := (hasDerivAt_pow 4 x).const_mul (5 : ℝ)
    convert (((d1.fun_add d2).fun_sub d3).fun_add d4).fun_sub d5 using 1
    · ext t; simp
    · norm_num; ring
  have hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) (3 / 8)) polyQ := by
    apply convexOn_of_deriv2_nonneg (convex_Icc 0 (3 / 8))
    · exact (by unfold polyQ; fun_prop : Continuous polyQ).continuousOn
    · exact (fun x _ ↦ (hderiv1 x).differentiableAt.differentiableWithinAt)
    · exact (fun x _ ↦ (hderiv2 x).differentiableAt.differentiableWithinAt)
    · intro x hx
      rw [interior_Icc] at hx
      change 0 ≤ deriv (deriv polyQ) x
      rw [(hderiv2 x).deriv]
      have hx0 : 0 ≤ x := hx.1.le
      have hx1 : x ≤ 3 / 8 := hx.2.le
      have hcube : x ^ 3 ≤ (3 / 8) * x ^ 2 := by nlinarith [sq_nonneg x]
      have hquad : 0 ≤ 420 - 1260 * x + 532.5 * x ^ 2 := by
        have hid : 420 - 1260 * x + 532.5 * x ^ 2 =
            532.5 * (x - 3 / 8) ^ 2 + 860.625 * (3 / 8 - x) + 22.3828125 := by ring
        rw [hid]; nlinarith [sq_nonneg (x - 3 / 8)]
      linarith
  have hmono : MonotoneOn polyQ (Set.Icc (3 / 8 : ℝ) (9 / 16)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc (3 / 8) (9 / 16))
    · exact (by unfold polyQ; fun_prop : Continuous polyQ).continuousOn
    · exact (fun x _ ↦ (hderiv1 x).differentiableAt.differentiableWithinAt)
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hderiv1 x).deriv]
      have hx0 : 3 / 8 ≤ x := hx.1.le
      have hx1 : x ≤ 9 / 16 := hx.2.le
      have h1 : 65 ≤ 180 * x - 5 * x ^ 2 := by nlinarith
      have h2 : 65 * x ^ 2 ≤ 180 * x ^ 3 - 5 * x ^ 4 := by
        have := mul_le_mul_of_nonneg_left h1 (sq_nonneg x)
        linarith
      have h3 : 0 ≤ -45 + 420 * x - 565 * x ^ 2 := by
        have hprod : 0 ≤ (x - 3 / 8) * (9 / 16 - x) := mul_nonneg (by linarith) (by linarith)
        nlinarith
      linarith
  have hconv_max : ∀ {u v w : ℝ}, 0 ≤ u → u ≤ v → v ≤ w → w ≤ 3 / 8 →
      polyQ v ≤ max (polyQ u) (polyQ w) := by
    intro u v w hu0 huv hvw hw
    rcases eq_or_lt_of_le (huv.trans hvw) with hEq | hLt
    · have : v = u := by linarith
      subst this; exact le_max_left _ _
    · let t : ℝ := (v - u) / (w - u)
      have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
      have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have hcomb : (1 - t) • u + t • w = v := by
        simp only [smul_eq_mul, t]
        have hne : w - u ≠ 0 := by linarith
        field_simp [hne]; ring
      have hcu := hconv.2 ⟨hu0, by linarith⟩ ⟨by linarith, hw⟩ (by linarith : 0 ≤ 1 - t) ht0 (by ring)
      rw [hcomb] at hcu
      simp only [smul_eq_mul] at hcu
      calc polyQ v ≤ (1 - t) * polyQ u + t * polyQ w := hcu
        _ ≤ (1 - t) * max (polyQ u) (polyQ w) + t * max (polyQ u) (polyQ w) :=
            add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith))
              (mul_le_mul_of_nonneg_left (le_max_right _ _) ht0)
        _ = max (polyQ u) (polyQ w) := by ring
  rcases le_or_gt sb (3 / 8) with hsb | hsb
  · exact hconv_max h0 h1 h2 hsb
  · rcases le_or_gt (3 / 8) sa with hsa | hsa
    · exact (hmono ⟨hsa.trans h1, by linarith⟩ ⟨by linarith, h3⟩ h2).trans (le_max_right _ _)
    · rcases le_or_gt s (3 / 8) with hs | hs
      · have hle1 := hconv_max h0 h1 hs le_rfl
        have hle2 : polyQ (3 / 8) ≤ polyQ sb := hmono ⟨le_rfl, by norm_num⟩ ⟨hsb.le, h3⟩ hsb.le
        exact hle1.trans (max_le (le_max_left _ _) (hle2.trans (le_max_right _ _)))
      · exact (hmono ⟨hs.le, by linarith⟩ ⟨hsb.le, h3⟩ h2).trans (le_max_right _ _)

/-- Fast 8th power for kernel verification. -/
def pow8Nat (n : ℕ) : ℕ :=
  let a := n * n
  let b := a * a
  b * b

lemma pow8Nat_eq (n : ℕ) : pow8Nat n = n ^ 8 := by
  unfold pow8Nat; ring

/-- Integer-scaled polynomial `128^10 * polyQ (m / 128^2)` in Horner form for fast kernel evaluation. -/
def polyQInt (m : ℕ) : ℤ :=
  let M : ℤ := 16384
  let mz : ℤ := m
  let M2 : ℤ := M * M
  let M3 : ℤ := M2 * M
  let M4 : ℤ := M2 * M2
  let M5 : ℤ := M4 * M
  M5 - 45 * mz * M4 + 210 * (mz * mz) * M3 - 210 * (mz * mz * mz) * M2 +
    45 * (mz * mz * mz * mz) * M - mz * mz * mz * mz * mz

lemma polyQInt_cast (m : ℕ) :
    (polyQInt m : ℝ) = (128 : ℝ) ^ (10 : ℕ) * polyQ ((m : ℝ) / (128 : ℝ) ^ 2) := by
  unfold polyQInt polyQ
  push_cast
  ring

/-- Single-cell boolean verifier for cell `[j/128, (j+1)/128]` with witness `(s_lo, s_hi, q)`. -/
def checkCell (j : ℕ) (w : ℕ × ℕ × ℤ) : Bool :=
  let s_lo := w.1
  let s_hi := w.2.1
  let q := w.2.2
  let va := j * (96 - j)
  let vb := (j + 1) * (95 - j)
  let v_lo := min va vb
  let v_hi := max va vb
  let w_lo : ℤ := (s_lo * (95 - j) * (127 - j) : ℕ)
  let w_hi : ℤ := (s_hi * (96 - j) * (128 - j) : ℕ)
  let Q_hi : ℤ := max (polyQInt (j * j)) (polyQInt ((j + 1) * (j + 1)))
  let D_lo : ℤ := (pow8Nat (16384 + j * j) : ℕ)
  let D_hi : ℤ := (pow8Nat (16384 + (j + 1) * (j + 1)) : ℕ)
  decide (s_lo * s_lo ≤ v_lo * 256) &&
  decide (v_hi * 256 ≤ s_hi * s_hi) &&
  if Q_hi ≤ 0 then
    decide (1073741824 * w_lo * Q_hi ≤ q * D_hi)
  else
    decide (1073741824 * w_hi * Q_hi ≤ q * D_lo)

/-- 96-cell witness table `(s_lo, s_hi, q)` on `[0, 3/4]` with width `1/128` and scale `2^20`,
partitioned into four dyadic subintervals (`[0, 3/16]`, `[3/16, 3/8]`, `[3/8, 9/16]`, `[9/16, 3/4]`)
so every `decide` call stays well below `maxRecDepth`. -/
def cellWitnesses_0_to_3_16 : List (ℕ × ℕ × ℤ) := [
  (0, 156, 469), (155, 220, 646), (219, 268, 765), (267, 307, 847), (306, 342, 904), (341, 372, 936),
  (371, 400, 951), (399, 425, 947), (424, 448, 927), (447, 470, 894), (469, 490, 848), (489, 508, 790),
  (507, 526, 725), (525, 543, 651), (542, 558, 569), (557, 573, 484), (572, 587, 394), (586, 600, 303),
  (599, 612, 209), (611, 624, 117), (623, 635, 25), (634, 646, -60), (645, 656, -141), (655, 666, -218)
]

def cellWitnesses_3_16_to_3_8 : List (ℕ × ℕ × ℤ) := [
  (665, 675, -291), (674, 683, -359), (682, 691, -420), (690, 699, -476), (698, 706, -526), (705, 712, -569),
  (711, 719, -605), (718, 725, -635), (724, 730, -659), (729, 735, -675), (734, 740, -686), (739, 744, -691),
  (743, 748, -690), (747, 752, -684), (751, 755, -674), (754, 758, -659), (757, 760, -640), (759, 762, -618),
  (761, 764, -593), (763, 766, -565), (765, 767, -536), (766, 768, -504), (767, 768, -472), (767, 768, -437)
]

def cellWitnesses_3_8_to_9_16 : List (ℕ × ℕ × ℤ) := [
  (767, 768, -401), (767, 768, -366), (766, 768, -331), (765, 767, -297), (763, 766, -264), (761, 764, -232),
  (759, 762, -202), (757, 760, -174), (754, 758, -147), (751, 755, -123), (747, 752, -100), (743, 748, -79),
  (739, 744, -60), (734, 740, -42), (729, 735, -27), (724, 730, -14), (718, 725, -2), (711, 719, 9),
  (705, 712, 19), (698, 706, 26), (690, 699, 33), (682, 691, 38), (674, 683, 41), (665, 675, 44)
]

def cellWitnesses_9_16_to_3_4 : List (ℕ × ℕ × ℤ) := [
  (655, 666, 45), (645, 656, 46), (634, 646, 46), (623, 635, 45), (611, 624, 43), (599, 612, 41),
  (586, 600, 39), (572, 587, 36), (557, 573, 34), (542, 558, 31), (525, 543, 28), (507, 526, 25),
  (489, 508, 22), (469, 490, 19), (447, 470, 16), (424, 448, 13), (399, 425, 11), (371, 400, 9),
  (341, 372, 7), (306, 342, 5), (267, 307, 4), (219, 268, 2), (155, 220, 2), (0, 156, 1)
]

def cellWitnesses : List (ℕ × ℕ × ℤ) :=
  cellWitnesses_0_to_3_16 ++ cellWitnesses_3_16_to_3_8 ++
    cellWitnesses_3_8_to_9_16 ++ cellWitnesses_9_16_to_3_4

def checkAllAux (j : ℕ) : List (ℕ × ℕ × ℤ) → Bool
  | [] => true
  | w :: ws => checkCell j w && checkAllAux (j + 1) ws

lemma checkAllAux_append (j : ℕ) (l₁ l₂ : List (ℕ × ℕ × ℤ)) :
    checkAllAux j (l₁ ++ l₂) = (checkAllAux j l₁ && checkAllAux (j + l₁.length) l₂) := by
  induction l₁ generalizing j with
  | nil => simp [checkAllAux]
  | cons w ws ih =>
    simp only [List.cons_append, checkAllAux, List.length_cons, ih, Bool.and_assoc,
      show j + 1 + ws.length = j + (ws.length + 1) by omega]

lemma checkAllAux_0_to_3_16 : checkAllAux 0 cellWitnesses_0_to_3_16 = true := by decide
lemma checkAllAux_3_16_to_3_8 : checkAllAux 24 cellWitnesses_3_16_to_3_8 = true := by decide
lemma checkAllAux_3_8_to_9_16 : checkAllAux 48 cellWitnesses_3_8_to_9_16 = true := by decide
lemma checkAllAux_9_16_to_3_4 : checkAllAux 72 cellWitnesses_9_16_to_3_4 = true := by decide

lemma cellWitnesses_0_to_3_16_length : cellWitnesses_0_to_3_16.length = 24 := by decide
lemma cellWitnesses_3_16_to_3_8_length : cellWitnesses_3_16_to_3_8.length = 24 := by decide
lemma cellWitnesses_3_8_to_9_16_length : cellWitnesses_3_8_to_9_16.length = 24 := by decide
lemma cellWitnesses_9_16_to_3_4_length : cellWitnesses_9_16_to_3_4.length = 24 := by decide

lemma checkAllAux_true : checkAllAux 0 cellWitnesses = true := by
  simp only [cellWitnesses, checkAllAux_append, List.length_append,
    cellWitnesses_0_to_3_16_length, cellWitnesses_3_16_to_3_8_length, cellWitnesses_3_8_to_9_16_length]
  norm_num only
  rw [checkAllAux_0_to_3_16, checkAllAux_3_16_to_3_8, checkAllAux_3_8_to_9_16, checkAllAux_9_16_to_3_4]
  rfl

lemma cellWitnesses_length : cellWitnesses.length = 96 := by
  simp only [cellWitnesses, List.length_append,
    cellWitnesses_0_to_3_16_length, cellWitnesses_3_16_to_3_8_length,
    cellWitnesses_3_8_to_9_16_length, cellWitnesses_9_16_to_3_4_length]

lemma cellWitnesses_0_to_3_16_sum : (cellWitnesses_0_to_3_16.map (fun w ↦ w.2.2)).sum = 12982 := by decide
lemma cellWitnesses_3_16_to_3_8_sum : (cellWitnesses_3_16_to_3_8.map (fun w ↦ w.2.2)).sum = -13664 := by decide
lemma cellWitnesses_3_8_to_9_16_sum : (cellWitnesses_3_8_to_9_16.map (fun w ↦ w.2.2)).sum = -2651 := by decide
lemma cellWitnesses_9_16_to_3_4_sum : (cellWitnesses_9_16_to_3_4.map (fun w ↦ w.2.2)).sum = 570 := by decide

lemma cellWitnesses_sum_eq : (cellWitnesses.map (fun w ↦ w.2.2)).sum = -2763 := by
  simp only [cellWitnesses, List.map_append, List.sum_append,
    cellWitnesses_0_to_3_16_sum, cellWitnesses_3_16_to_3_8_sum,
    cellWitnesses_3_8_to_9_16_sum, cellWitnesses_9_16_to_3_4_sum]
  norm_num

lemma checkCell_of_checkAllAux {j k : ℕ} {l : List (ℕ × ℕ × ℤ)}
    (hall : checkAllAux k l = true) (hk : j < l.length) :
    checkCell (k + j) (l[j]'hk) = true := by
  induction l generalizing j k with
  | nil => simp at hk
  | cons w ws ih =>
    simp only [checkAllAux, Bool.and_eq_true] at hall
    cases j with
    | zero => simpa using hall.1
    | succ m =>
      have hm : m < ws.length := Nat.lt_of_succ_lt_succ hk
      have hrec := ih hall.2 hm
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrec

lemma integral_cell_le_witness {j : ℕ} (hj : j < 96) {w : ℕ × ℕ × ℤ} (hw : checkCell j w = true) :
    ∫ r in ((j : ℝ) / 128)..(((j + 1 : ℕ) : ℝ) / 128), integrandI (3 / 4) r ≤ (w.2.2 : ℝ) / 1048576 := by
  let a : ℝ := (j : ℝ) / 128
  let b : ℝ := ((j + 1 : ℕ) : ℝ) / 128
  have hab : a ≤ b := by simp only [a, b]; push_cast; linarith
  have ha0 : 0 ≤ a := by positivity
  have hb34 : b ≤ 3 / 4 := by
    have hj1 : (j + 1 : ℝ) ≤ 96 := by exact_mod_cast hj
    simp only [b]; push_cast; linarith
  have hI_cont : Continuous (integrandI (3 / 4)) := by
    unfold integrandI polyQ
    apply Continuous.mul
    · fun_prop
    · exact Continuous.div (by fun_prop) (by fun_prop) (fun r ↦ by positivity)
  -- Unpack checkCell j w = true
  let s_lo := w.1
  let s_hi := w.2.1
  let q := w.2.2
  let va : ℕ := j * (96 - j)
  let vb : ℕ := (j + 1) * (95 - j)
  let v_lo : ℕ := min va vb
  let v_hi : ℕ := max va vb
  let w_lo : ℤ := (s_lo * (95 - j) * (127 - j) : ℕ)
  let w_hi : ℤ := (s_hi * (96 - j) * (128 - j) : ℕ)
  let Q_hi : ℤ := max (polyQInt (j * j)) (polyQInt ((j + 1) * (j + 1)))
  let D_lo : ℤ := (pow8Nat (16384 + j * j) : ℕ)
  let D_hi : ℤ := (pow8Nat (16384 + (j + 1) * (j + 1)) : ℕ)
  simp only [checkCell, Bool.and_eq_true, decide_eq_true_eq] at hw
  rcases hw with ⟨⟨hs_lo_nat, hs_hi_nat⟩, hq_cond⟩
  have hpt : ∀ r ∈ Set.Icc a b, integrandI (3 / 4) r ≤ (q : ℝ) / 1048576 * 128 := by
    intro r ⟨hra, hrb⟩
    have hr0 : 0 ≤ r := ha0.trans hra
    have hr34 : r ≤ 3 / 4 := hrb.trans hb34
    -- Monotonicity of r * (3/4 - r) on [a, b] (grid point 48/128 = 3/8 splits the parabola)
    have hquad_bounds : min (a * (3 / 4 - a)) (b * (3 / 4 - b)) ≤ r * (3 / 4 - r) ∧
        r * (3 / 4 - r) ≤ max (a * (3 / 4 - a)) (b * (3 / 4 - b)) := by
      by_cases hj48 : j < 48
      · have hb38 : b ≤ 3 / 8 := by
          have : (j + 1 : ℝ) ≤ 48 := by exact_mod_cast hj48
          simp only [b]; push_cast; linarith
        have hlo : a * (3 / 4 - a) ≤ r * (3 / 4 - r) := by nlinarith
        have hhi : r * (3 / 4 - r) ≤ b * (3 / 4 - b) := by nlinarith
        exact ⟨(min_le_left _ _).trans hlo, hhi.trans (le_max_right _ _)⟩
      · have ha38 : 3 / 8 ≤ a := by
          have : (48 : ℝ) ≤ j := by exact_mod_cast Nat.le_of_not_lt hj48
          simp only [a]; linarith
        have hlo : b * (3 / 4 - b) ≤ r * (3 / 4 - r) := by nlinarith
        have hhi : r * (3 / 4 - r) ≤ a * (3 / 4 - a) := by nlinarith
        exact ⟨(min_le_right _ _).trans hlo, hhi.trans (le_max_left _ _)⟩
    have hva_eq : a * (3 / 4 - a) = (va : ℝ) / (128 : ℝ) ^ 2 := by
      have hj96 : j ≤ 96 := hj.le
      simp only [va, a, Nat.cast_mul, Nat.cast_sub hj96]
      norm_num; ring
    have hvb_eq : b * (3 / 4 - b) = (vb : ℝ) / (128 : ℝ) ^ 2 := by
      have hj95 : j ≤ 95 := Nat.lt_succ_iff.mp hj
      simp only [vb, b, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hj95]
      norm_num; ring
    have hvlo_eq : min (a * (3 / 4 - a)) (b * (3 / 4 - b)) = (v_lo : ℝ) / (128 : ℝ) ^ 2 := by
      rw [hva_eq, hvb_eq]
      dsimp only [v_lo]
      rcases le_total va vb with h | h
      · rw [min_eq_left h, min_eq_left (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity))]
      · rw [min_eq_right h, min_eq_right (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity))]
    have hvhi_eq : max (a * (3 / 4 - a)) (b * (3 / 4 - b)) = (v_hi : ℝ) / (128 : ℝ) ^ 2 := by
      rw [hva_eq, hvb_eq]
      dsimp only [v_hi]
      rcases le_total va vb with h | h
      · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity))]
      · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity))]
    have hslo_le : (s_lo : ℝ) / (128 * 16) ≤ Real.sqrt (r * (3 / 4 - r)) := by
      rw [Real.le_sqrt (by positivity) (by nlinarith)]
      have hsq : (s_lo : ℝ) ^ 2 ≤ (v_lo : ℝ) * 256 := by
        have h1 : (s_lo : ℝ) * (s_lo : ℝ) ≤ (v_lo : ℝ) * 256 := by exact_mod_cast hs_lo_nat
        linarith [sq (s_lo : ℝ)]
      have h1 : ((s_lo : ℝ) / (128 * 16)) ^ 2 ≤ (v_lo : ℝ) / (128 : ℝ) ^ 2 := by
        rw [div_pow]; nlinarith
      exact h1.trans (hvlo_eq ▸ hquad_bounds.1)
    have hshi_ge : Real.sqrt (r * (3 / 4 - r)) ≤ (s_hi : ℝ) / (128 * 16) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have hsq : (v_hi : ℝ) * 256 ≤ (s_hi : ℝ) ^ 2 := by
        have h1 : (v_hi : ℝ) * 256 ≤ (s_hi : ℝ) * (s_hi : ℝ) := by exact_mod_cast hs_hi_nat
        linarith [sq (s_hi : ℝ)]
      have h1 : (v_hi : ℝ) / (128 : ℝ) ^ 2 ≤ ((s_hi : ℝ) / (128 * 16)) ^ 2 := by
        rw [div_pow]; nlinarith
      exact (hquad_bounds.2.trans hvhi_eq.le).trans h1
    have hw_lo_le : (w_lo : ℝ) / ((128 : ℝ) ^ 3 * 16) ≤ Real.sqrt (r * (3 / 4 - r)) * (3 / 4 - r) * (1 - r) := by
      have hj95 : j ≤ 95 := Nat.lt_succ_iff.mp hj
      have hj127 : j ≤ 127 := by omega
      have h34r : ((95 - j : ℕ) : ℝ) / 128 ≤ 3 / 4 - r := by
        rw [Nat.cast_sub hj95]; simp only [b] at hrb; push_cast at hrb ⊢; linarith
      have h1r : ((127 - j : ℕ) : ℝ) / 128 ≤ 1 - r := by
        rw [Nat.cast_sub hj127]; simp only [b] at hrb; push_cast at hrb ⊢; linarith
      have hw_eq : (w_lo : ℝ) / ((128 : ℝ) ^ 3 * 16) =
          ((s_lo : ℝ) / (128 * 16)) * (((95 - j : ℕ) : ℝ) / 128) * (((127 - j : ℕ) : ℝ) / 128) := by
        dsimp only [w_lo]
        rw [Int.cast_natCast, Nat.cast_mul, Nat.cast_mul]
        ring
      rw [hw_eq]
      gcongr
    have hw_hi_ge : Real.sqrt (r * (3 / 4 - r)) * (3 / 4 - r) * (1 - r) ≤ (w_hi : ℝ) / ((128 : ℝ) ^ 3 * 16) := by
      have hj96 : j ≤ 96 := hj.le
      have hj128 : j ≤ 128 := by omega
      have h34r : 3 / 4 - r ≤ ((96 - j : ℕ) : ℝ) / 128 := by
        rw [Nat.cast_sub hj96]; simp only [a] at hra; push_cast at hra ⊢; linarith
      have h1r : 1 - r ≤ ((128 - j : ℕ) : ℝ) / 128 := by
        rw [Nat.cast_sub hj128]; simp only [a] at hra; push_cast at hra ⊢; linarith
      have hw_eq : (w_hi : ℝ) / ((128 : ℝ) ^ 3 * 16) =
          ((s_hi : ℝ) / (128 * 16)) * (((96 - j : ℕ) : ℝ) / 128) * (((128 - j : ℕ) : ℝ) / 128) := by
        dsimp only [w_hi]
        rw [Int.cast_natCast, Nat.cast_mul, Nat.cast_mul]
        ring
      rw [hw_eq]
      have h0a : 0 ≤ 3 / 4 - r := by linarith
      have h0b : 0 ≤ 1 - r := by linarith
      gcongr
    have hQ_le : polyQ (r ^ 2) ≤ (Q_hi : ℝ) / (128 : ℝ) ^ (10 : ℕ) := by
      have ha2 : a ^ 2 ≤ r ^ 2 := by nlinarith
      have hb2 : r ^ 2 ≤ b ^ 2 := by nlinarith
      have hb2_916 : b ^ 2 ≤ 9 / 16 := by nlinarith
      have hqc := polyQ_le_max_endpoints (sq_nonneg a) ha2 hb2 hb2_916
      have hQa : polyQ (a ^ 2) = (polyQInt (j * j) : ℝ) / (128 : ℝ) ^ (10 : ℕ) := by
        rw [polyQInt_cast]
        have harg : ((j * j : ℕ) : ℝ) / (128 : ℝ) ^ 2 = a ^ 2 := by
          simp only [a, Nat.cast_mul]; ring
        rw [harg]; field_simp
      have hQb : polyQ (b ^ 2) = (polyQInt ((j + 1) * (j + 1)) : ℝ) / (128 : ℝ) ^ (10 : ℕ) := by
        rw [polyQInt_cast]
        have harg : (((j + 1) * (j + 1) : ℕ) : ℝ) / (128 : ℝ) ^ 2 = b ^ 2 := by
          simp only [b, Nat.cast_mul]; ring
        rw [harg]; field_simp
      rw [hQa, hQb] at hqc
      refine hqc.trans (le_of_eq ?_)
      dsimp only [Q_hi]
      rcases le_total (polyQInt (j * j)) (polyQInt ((j + 1) * (j + 1))) with h | h
      · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right (Int.cast_le.mpr h) (by positivity))]
      · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right (Int.cast_le.mpr h) (by positivity))]
    have hD_lo_le : (D_lo : ℝ) / (128 : ℝ) ^ (16 : ℕ) ≤ (1 + r ^ 2) ^ 8 := by
      have h1 : (D_lo : ℝ) / (128 : ℝ) ^ (16 : ℕ) = (1 + a ^ 2) ^ 8 := by
        have hcast : (D_lo : ℝ) = (((16384 + j * j : ℕ) : ℝ)) ^ 8 := by
          dsimp only [D_lo]; rw [Int.cast_natCast, pow8Nat_eq, Nat.cast_pow]
        have hbase : ((16384 + j * j : ℕ) : ℝ) / (128 : ℝ) ^ 2 = 1 + a ^ 2 := by
          simp only [a, Nat.cast_add, Nat.cast_mul]; norm_num; ring
        rw [hcast, show (128 : ℝ) ^ (16 : ℕ) = ((128 : ℝ) ^ 2) ^ 8 by norm_num, ← div_pow, hbase]
      rw [h1]
      exact pow_le_pow_left₀ (by positivity) (by nlinarith only [ha0, hra]) 8
    have hD_hi_ge : (1 + r ^ 2) ^ 8 ≤ (D_hi : ℝ) / (128 : ℝ) ^ (16 : ℕ) := by
      have h1 : (D_hi : ℝ) / (128 : ℝ) ^ (16 : ℕ) = (1 + b ^ 2) ^ 8 := by
        have hcast : (D_hi : ℝ) = (((16384 + (j + 1) * (j + 1) : ℕ) : ℝ)) ^ 8 := by
          dsimp only [D_hi]; rw [Int.cast_natCast, pow8Nat_eq, Nat.cast_pow]
        have hbase : ((16384 + (j + 1) * (j + 1) : ℕ) : ℝ) / (128 : ℝ) ^ 2 = 1 + b ^ 2 := by
          simp only [b, Nat.cast_add, Nat.cast_mul, Nat.cast_one]; norm_num; ring
        rw [hcast, show (128 : ℝ) ^ (16 : ℕ) = ((128 : ℝ) ^ 2) ^ 8 by norm_num, ← div_pow, hbase]
      rw [h1]
      exact pow_le_pow_left₀ (by positivity) (by nlinarith only [hr0, hrb]) 8
    have hD_lo_pos : (0 : ℝ) < D_lo := by
      dsimp only [D_lo]; rw [Int.cast_natCast, pow8Nat_eq]; push_cast; positivity
    have hD_hi_pos : (0 : ℝ) < D_hi := by
      dsimp only [D_hi]; rw [Int.cast_natCast, pow8Nat_eq]; push_cast; positivity
    unfold integrandI
    have hw_nonneg : 0 ≤ Real.sqrt (r * (3 / 4 - r)) * (3 / 4 - r) * (1 - r) := by
      have h1 : 0 ≤ 3 / 4 - r := sub_nonneg.mpr hr34
      have h2 : 0 ≤ 1 - r := by linarith only [hr34]
      positivity
    have hden_pos : 0 < (1 + r ^ 2) ^ 8 := by positivity
    split_ifs at hq_cond with hQneg
    · rw [decide_eq_true_eq] at hq_cond
      have hQnegR : (Q_hi : ℝ) ≤ 0 := Int.cast_nonpos.mpr hQneg
      have hdiv_le : polyQ (r ^ 2) / (1 + r ^ 2) ^ 8 ≤
          ((Q_hi : ℝ) / (128 : ℝ) ^ (10 : ℕ)) / ((D_hi : ℝ) / (128 : ℝ) ^ (16 : ℕ)) := by
        have hstep1 : polyQ (r ^ 2) / (1 + r ^ 2) ^ 8 ≤ ((Q_hi : ℝ) / (128 : ℝ) ^ (10 : ℕ)) / (1 + r ^ 2) ^ 8 :=
          div_le_div_of_nonneg_right hQ_le hden_pos.le
        have hstep2 : ((Q_hi : ℝ) / (128 : ℝ) ^ (10 : ℕ)) / (1 + r ^ 2) ^ 8 ≤
            ((Q_hi : ℝ) / (128 : ℝ) ^ (10 : ℕ)) / ((D_hi : ℝ) / (128 : ℝ) ^ (16 : ℕ)) := by
          rw [div_le_div_iff₀ hden_pos (div_pos hD_hi_pos (by positivity))]
          have hQn : (Q_hi : ℝ) / (128 : ℝ) ^ (10 : ℕ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hQnegR (by positivity)
          exact mul_le_mul_of_nonpos_left hD_hi_ge hQn
        exact hstep1.trans hstep2
      have hprod_le : Real.sqrt (r * (3 / 4 - r)) * (3 / 4 - r) * (1 - r) * (polyQ (r ^ 2) / (1 + r ^ 2) ^ 8) ≤
          ((w_lo : ℝ) / ((128 : ℝ) ^ 3 * 16)) * (((Q_hi : ℝ) / (128 : ℝ) ^ (10 : ℕ)) / ((D_hi : ℝ) / (128 : ℝ) ^ (16 : ℕ))) := by
        have hstep1 := mul_le_mul_of_nonneg_left hdiv_le hw_nonneg
        have hfrac_neg : ((Q_hi : ℝ) / (128 : ℝ) ^ (10 : ℕ)) / ((D_hi : ℝ) / (128 : ℝ) ^ (16 : ℕ)) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hQnegR (by positivity)) (by positivity)
        exact hstep1.trans (mul_le_mul_of_nonpos_right hw_lo_le hfrac_neg)
      have hqZ : (1073741824 : ℤ) * w_lo * Q_hi ≤ q * D_hi := hq_cond
      have hqR : (1073741824 : ℝ) * (w_lo : ℝ) * (Q_hi : ℝ) ≤ (q : ℝ) * (D_hi : ℝ) := by
        have := Int.cast_le (R := ℝ).mpr hqZ
        push_cast at this
        exact this
      refine hprod_le.trans ?_
      have hsimp : ((w_lo : ℝ) / ((128 : ℝ) ^ 3 * 16)) * (((Q_hi : ℝ) / (128 : ℝ) ^ (10 : ℕ)) / ((D_hi : ℝ) / (128 : ℝ) ^ (16 : ℕ))) =
          ((1073741824 : ℝ) * (w_lo : ℝ) * (Q_hi : ℝ)) / (D_hi : ℝ) / 1048576 * 128 := by
        field_simp [hD_hi_pos.ne']; ring
      rw [hsimp]
      have hdiv_q : ((1073741824 : ℝ) * (w_lo : ℝ) * (Q_hi : ℝ)) / (D_hi : ℝ) ≤ (q : ℝ) :=
        (div_le_iff₀ hD_hi_pos).mpr hqR
      linarith only [hdiv_q]
    · rw [decide_eq_true_eq] at hq_cond
      push Not at hQneg
      have hQposR : (0 : ℝ) < Q_hi := Int.cast_pos.mpr hQneg
      have hdiv_le : polyQ (r ^ 2) / (1 + r ^ 2) ^ 8 ≤
          ((Q_hi : ℝ) / (128 : ℝ) ^ (10 : ℕ)) / ((D_lo : ℝ) / (128 : ℝ) ^ (16 : ℕ)) := by
        have hstep1 : polyQ (r ^ 2) / (1 + r ^ 2) ^ 8 ≤ ((Q_hi : ℝ) / (128 : ℝ) ^ (10 : ℕ)) / (1 + r ^ 2) ^ 8 :=
          div_le_div_of_nonneg_right hQ_le hden_pos.le
        have hstep2 : ((Q_hi : ℝ) / (128 : ℝ) ^ (10 : ℕ)) / (1 + r ^ 2) ^ 8 ≤
            ((Q_hi : ℝ) / (128 : ℝ) ^ (10 : ℕ)) / ((D_lo : ℝ) / (128 : ℝ) ^ (16 : ℕ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hD_lo_le
        exact hstep1.trans hstep2
      have hprod_le : Real.sqrt (r * (3 / 4 - r)) * (3 / 4 - r) * (1 - r) * (polyQ (r ^ 2) / (1 + r ^ 2) ^ 8) ≤
          ((w_hi : ℝ) / ((128 : ℝ) ^ 3 * 16)) * (((Q_hi : ℝ) / (128 : ℝ) ^ (10 : ℕ)) / ((D_lo : ℝ) / (128 : ℝ) ^ (16 : ℕ))) := by
        have hstep1 := mul_le_mul_of_nonneg_left hdiv_le hw_nonneg
        have hstep2 := mul_le_mul_of_nonneg_right hw_hi_ge (by positivity : 0 ≤ ((Q_hi : ℝ) / (128 : ℝ) ^ (10 : ℕ)) / ((D_lo : ℝ) / (128 : ℝ) ^ (16 : ℕ)))
        exact hstep1.trans hstep2
      have hqZ : (1073741824 : ℤ) * w_hi * Q_hi ≤ q * D_lo := hq_cond
      have hqR : (1073741824 : ℝ) * (w_hi : ℝ) * (Q_hi : ℝ) ≤ (q : ℝ) * (D_lo : ℝ) := by
        have := Int.cast_le (R := ℝ).mpr hqZ
        push_cast at this
        exact this
      refine hprod_le.trans ?_
      have hsimp : ((w_hi : ℝ) / ((128 : ℝ) ^ 3 * 16)) * (((Q_hi : ℝ) / (128 : ℝ) ^ (10 : ℕ)) / ((D_lo : ℝ) / (128 : ℝ) ^ (16 : ℕ))) =
          ((1073741824 : ℝ) * (w_hi : ℝ) * (Q_hi : ℝ)) / (D_lo : ℝ) / 1048576 * 128 := by
        field_simp [hD_lo_pos.ne']; ring
      rw [hsimp]
      have hdiv_q : ((1073741824 : ℝ) * (w_hi : ℝ) * (Q_hi : ℝ)) / (D_lo : ℝ) ≤ (q : ℝ) :=
        (div_le_iff₀ hD_lo_pos).mpr hqR
      linarith only [hdiv_q]
  rw [intervalIntegral.integral_of_le hab]
  calc
    ∫ r in Set.Ioc a b, integrandI (3 / 4) r
      ≤ ∫ _ in Set.Ioc a b, ((q : ℝ) / 1048576 * 128) :=
        MeasureTheory.setIntegral_mono_on
          (hI_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
          (integrableOn_const (measure_Ioc_lt_top (a := a) (b := b)).ne)
          measurableSet_Ioc (fun r hr ↦ hpt r (Set.Ioc_subset_Icc_self hr))
    _ = (b - a) * ((q : ℝ) / 1048576 * 128) := by
        rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
    _ = (q : ℝ) / 1048576 := by
        simp only [a, b]; push_cast; ring

/-- Certified strict upper bound `I(3/4) < -1 / 500`. -/
theorem integralI_three_quarters_lt : integralI (3 / 4) < -(1 : ℝ) / 500 := by
  have hI_cont : Continuous (integrandI (3 / 4)) := by
    unfold integrandI polyQ
    apply Continuous.mul
    · fun_prop
    · exact Continuous.div (by fun_prop) (by fun_prop) (fun r ↦ by positivity)
  have hchain : ∀ (k : ℕ) (l : List (ℕ × ℕ × ℤ)),
      k + l.length ≤ 96 → checkAllAux k l = true →
      ∫ r in ((k : ℝ) / 128)..(((k + l.length : ℕ) : ℝ) / 128), integrandI (3 / 4) r ≤
        (((l.map (fun w ↦ w.2.2)).sum : ℤ) : ℝ) / 1048576 := by
    intro k l
    induction l generalizing k with
    | nil =>
      intro _ _
      simp
    | cons w ws ih =>
      intro hlen hall
      simp only [checkAllAux, Bool.and_eq_true] at hall
      have hk96 : k < 96 := by simp at hlen; omega
      have hstep1 := integral_cell_le_witness hk96 hall.1
      have hlen' : (k + 1) + ws.length ≤ 96 := by simp at hlen; omega
      have hstep2 := ih (k + 1) hlen' hall.2
      have hsplit : ∫ r in ((k : ℝ) / 128)..(((k + (w :: ws).length : ℕ) : ℝ) / 128), integrandI (3 / 4) r =
          (∫ r in ((k : ℝ) / 128)..(((k + 1 : ℕ) : ℝ) / 128), integrandI (3 / 4) r) +
          (∫ r in (((k + 1 : ℕ) : ℝ) / 128)..((((k + 1) + ws.length : ℕ) : ℝ) / 128), integrandI (3 / 4) r) := by
        have heq_len : k + (w :: ws).length = (k + 1) + ws.length := by simp; omega
        rw [heq_len]
        exact (intervalIntegral.integral_add_adjacent_intervals
          (hI_cont.intervalIntegrable _ _) (hI_cont.intervalIntegrable _ _)).symm
      rw [hsplit]
      simp only [List.map_cons, List.sum_cons, Int.cast_add, add_div]
      exact add_le_add hstep1 hstep2
  have h96 : ∫ r in ((0 : ℕ) : ℝ) / 128..(((0 + cellWitnesses.length : ℕ) : ℝ) / 128), integrandI (3 / 4) r ≤
      (((cellWitnesses.map (fun w ↦ w.2.2)).sum : ℤ) : ℝ) / 1048576 :=
    hchain 0 cellWitnesses (by rw [cellWitnesses_length]) checkAllAux_true
  have h0 : ((0 : ℕ) : ℝ) / 128 = 0 := by norm_num
  have hlen : (((0 + cellWitnesses.length : ℕ) : ℝ) / 128) = 3 / 4 := by
    rw [cellWitnesses_length]; norm_num
  rw [h0, hlen, cellWitnesses_sum_eq] at h96
  unfold integralI
  norm_num at h96 ⊢
  linarith

/-! ### Part 4: Main negative-sign theorem for all `0 < e ≤ 2⁻²⁵⁶` -/

/-- **Negative sign of the weighted Bergman kernel on `D_e`** for all `0 < e ≤ 2⁻²⁵⁶`:
`(weightedKernel (fiberRadius (3 / 4) e) ((1 - e^2 : ℝ) : ℂ) (-((1 - e^2 : ℝ) : ℂ))).re < 0`. -/
theorem weightedKernel_neg_three_quarters {e : ℝ} (he0 : 0 < e) (he : e ≤ (2 : ℝ)⁻¹ ^ (256 : ℕ)) :
    (weightedKernel (fiberRadius (3 / 4) e) ((1 - e ^ 2 : ℝ) : ℂ) (-((1 - e ^ 2 : ℝ) : ℂ))).re < 0 := by
  have he14 : e ≤ 1 / 4 := he.trans (by norm_num)
  have he1 : e < 1 := lt_of_le_of_lt he14 (by norm_num)
  have hsqe_pos : 0 < Real.sqrt e := Real.sqrt_pos.mpr he0
  have hes_pos : 0 < e * Real.sqrt e := mul_pos he0 hsqe_pos
  have hsqe_le : Real.sqrt e ≤ (2 : ℝ)⁻¹ ^ (128 : ℕ) := by
    rw [show (2 : ℝ)⁻¹ ^ (128 : ℕ) = Real.sqrt ((2 : ℝ)⁻¹ ^ (256 : ℕ)) by
      rw [show (2 : ℝ)⁻¹ ^ (256 : ℕ) = ((2 : ℝ)⁻¹ ^ (128 : ℕ)) ^ 2 by ring, Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt he
  have hpert_raw := perturbation_reduction_three_quarters he0 he14
  have hneg_eq : ((-(1 - e ^ 2 : ℝ) : ℂ)) = -((1 - e ^ 2 : ℝ) : ℂ) := by simp
  rw [hneg_eq] at hpert_raw
  have hpert : |(e * Real.sqrt e)⁻¹ * (weightedKernel (fiberRadius (3 / 4) e)
      ((1 - e ^ 2 : ℝ) : ℂ) (-((1 - e ^ 2 : ℝ) : ℂ))).re -
      (e * Real.sqrt e)⁻¹ * firstVariationL (3 / 4) e| ≤ (2 : ℝ)⁻¹ ^ (100 : ℕ) := by
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hes_pos)]
    calc
      (e * Real.sqrt e)⁻¹ * |_|
        ≤ (e * Real.sqrt e)⁻¹ * (41416728 * e ^ 2) := mul_le_mul_of_nonneg_left hpert_raw (by positivity)
      _ = 41416728 * Real.sqrt e := by
          have he_sq : e = Real.sqrt e * Real.sqrt e := (Real.mul_self_sqrt he0.le).symm
          have h1 : e ^ 2 = (e * Real.sqrt e) * Real.sqrt e := by
            calc e ^ 2 = e * e := sq e
              _ = e * (Real.sqrt e * Real.sqrt e) := by rw [← he_sq]
              _ = (e * Real.sqrt e) * Real.sqrt e := by ring
          rw [h1]
          field_simp [hes_pos.ne']
      _ ≤ 41416728 * (2 : ℝ)⁻¹ ^ (128 : ℕ) := mul_le_mul_of_nonneg_left hsqe_le (by norm_num)
      _ ≤ (2 : ℝ)⁻¹ ^ (100 : ℕ) := by norm_num
  let d : ℝ := (2 : ℝ)⁻¹ ^ (32 : ℕ)
  have hd_pos : 0 < d := by positivity
  have hd_le : d ≤ 3 / 4 := by norm_num [d]
  have hpolar_eq := firstVariationL_polar (a := 3 / 4) (by norm_num) (by norm_num) he0 he1
  have hPhi_int0 := intervalIntegrable_Phi_e (a := 3 / 4) (by norm_num) (by norm_num) he0
  have hI_cont : Continuous (integrandI (3 / 4)) := by
    unfold integrandI polyQ
    apply Continuous.mul
    · fun_prop
    · exact Continuous.div (by fun_prop) (by fun_prop) (fun r ↦ by positivity)
  have hPhi_split : ∫ r in (0 : ℝ)..(3 / 4 : ℝ), (1 - r) * r * Phi_e (3 / 4) e r =
      (∫ r in (0 : ℝ)..d, (1 - r) * r * Phi_e (3 / 4) e r) +
      (∫ r in d..(3 / 4 : ℝ), (1 - r) * r * Phi_e (3 / 4) e r) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hPhi_int0.mono_set (Set.uIcc_subset_uIcc_left (by rw [Set.uIcc_of_le (by norm_num)]; exact ⟨hd_pos.le, hd_le⟩)))
      (hPhi_int0.mono_set (Set.uIcc_subset_uIcc_right (by rw [Set.uIcc_of_le (by norm_num)]; exact ⟨hd_pos.le, hd_le⟩)))).symm
  have hI_split : integralI (3 / 4) =
      (∫ r in (0 : ℝ)..d, integrandI (3 / 4) r) + (∫ r in d..(3 / 4 : ℝ), integrandI (3 / 4) r) := by
    unfold integralI
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hI_cont.intervalIntegrable 0 d) (hI_cont.intervalIntegrable d (3 / 4))).symm
  obtain ⟨hsmall1, hsmall2⟩ := small_radii_bound he0 he
  have hlarge := large_radii_bound he0 he
  have hpolar_diff : |(e * Real.sqrt e)⁻¹ * firstVariationL (3 / 4) e -
      (384 * Real.sqrt 2 / Real.pi) * integralI (3 / 4)| ≤
      (2 : ℝ)⁻¹ ^ (19 : ℕ) + (2 : ℝ)⁻¹ ^ (38 : ℕ) + (2 : ℝ)⁻¹ ^ (58 : ℕ) := by
    rw [hpolar_eq, hPhi_split, hI_split]
    let t1 : ℝ := (1 / Real.pi) * ∫ r in (0 : ℝ)..d, (1 - r) * r * Phi_e (3 / 4) e r
    let t2 : ℝ := (384 * Real.sqrt 2 / Real.pi) * ∫ r in (0 : ℝ)..d, integrandI (3 / 4) r
    let t3 : ℝ := (1 / Real.pi) * (∫ r in d..(3 / 4 : ℝ), (1 - r) * r * Phi_e (3 / 4) e r) -
      (384 * Real.sqrt 2 / Real.pi) * (∫ r in d..(3 / 4 : ℝ), integrandI (3 / 4) r)
    have hsplit : (1 / Real.pi) * ((∫ r in (0 : ℝ)..d, (1 - r) * r * Phi_e (3 / 4) e r) +
        (∫ r in d..(3 / 4 : ℝ), (1 - r) * r * Phi_e (3 / 4) e r)) -
        (384 * Real.sqrt 2 / Real.pi) * ((∫ r in (0 : ℝ)..d, integrandI (3 / 4) r) +
        (∫ r in d..(3 / 4 : ℝ), integrandI (3 / 4) r)) =
        (t1 + (-t2)) + t3 := by
      simp only [t1, t2, t3]; ring
    rw [hsplit]
    have htri : |(t1 + -t2) + t3| ≤ |t1| + |t2| + |t3| := by
      calc |(t1 + -t2) + t3| ≤ |t1 + -t2| + |t3| := abs_add_le (t1 + -t2) t3
        _ ≤ (|t1| + |-t2|) + |t3| := add_le_add (abs_add_le t1 (-t2)) le_rfl
        _ = |t1| + |t2| + |t3| := by rw [abs_neg]
    have ht1 : |t1| ≤ (2 : ℝ)⁻¹ ^ (19 : ℕ) := hsmall1
    have ht2 : |t2| ≤ (2 : ℝ)⁻¹ ^ (38 : ℕ) := hsmall2
    have ht3 : |t3| ≤ (2 : ℝ)⁻¹ ^ (58 : ℕ) := hlarge
    linarith
  have hconst_gt : (96 : ℝ) < 384 * Real.sqrt 2 / Real.pi := by
    rw [lt_div_iff₀ Real.pi_pos]
    have hsq2 : (1 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    nlinarith
  have hI_neg := integralI_three_quarters_lt
  have hlead : (384 * Real.sqrt 2 / Real.pi) * integralI (3 / 4) < -(96 : ℝ) / 500 := by
    have h1 : (384 * Real.sqrt 2 / Real.pi) * integralI (3 / 4) < (384 * Real.sqrt 2 / Real.pi) * (-(1 : ℝ) / 500) :=
      mul_lt_mul_of_pos_left hI_neg (by positivity)
    linarith
  have hscaled_neg : (e * Real.sqrt e)⁻¹ * (weightedKernel (fiberRadius (3 / 4) e)
      ((1 - e ^ 2 : ℝ) : ℂ) (-((1 - e ^ 2 : ℝ) : ℂ))).re < 0 := by
    have h1 := (abs_le.mp hpert).2
    have h2 := (abs_le.mp hpolar_diff).2
    have hnum : (-(96 : ℝ) / 500) + ((2 : ℝ)⁻¹ ^ (19 : ℕ) + (2 : ℝ)⁻¹ ^ (38 : ℕ) + (2 : ℝ)⁻¹ ^ (58 : ℕ)) +
        (2 : ℝ)⁻¹ ^ (100 : ℕ) < 0 := by norm_num
    linarith
  by_contra hge
  push Not at hge
  have : 0 ≤ (e * Real.sqrt e)⁻¹ * (weightedKernel (fiberRadius (3 / 4) e)
      ((1 - e ^ 2 : ℝ) : ℂ) (-((1 - e ^ 2 : ℝ) : ℂ))).re :=
    mul_nonneg (inv_nonneg.mpr hes_pos.le) hge
  linarith

end TruthMines.LuQiKengBergmanZeros
