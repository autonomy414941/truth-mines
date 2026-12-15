/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Rectangle
public import TruthMines.GoldbachConjecture.CesaroAPBridgeAndPrimePowerRemoval
public import TruthMines.GoldbachConjecture.RiemannZetaFullHeightLogDeriv

/-!
# Contour-Shift Evaluation of Linear Cesàro Prime Sums and Unconditional Page–Siegel–Walfisz Odd-AP Discrepancy Bounds

This twenty-second module of the `GoldbachConjecture` flagship campaign closes Phase 14 by shifting
the Perron–Cesàro vertical contour from `c = 1 + 1 / log Y` into the full-height zero-free strip
established in `RiemannZetaFullHeightLogDeriv.lean` (Module 20) and
`PageTheoremAndUniformLogDeriv.lean` (Module 21), discharging **both** the principal ($q = 1$)
prime-number-theorem input and the non-exceptional Dirichlet character odd-AP discrepancy input
(`nonExceptionalOddAPDiscrepancy`) unconditionally at every polylogarithmic scale:

1. **Exact Perron–Cesàro Vertical-Line Kernel Identity (`Section 1`)**:
   - `perronCesaroKernel (u : ℝ) (z : ℂ) := (u : ℂ) ^ (z + 1) / (z * (z + 1))`.
   - `integral_perronCesaroKernel_vertical`: proves that for every `c > 0` and every `u > 0`,
     `(∫ t : ℝ, perronCesaroKernel u (c + t * I)) / (2 * π) = ((max (u - 1) 0 : ℝ) : ℂ)`,
     by shifting `[c, R] × [-R, R]` right when `0 < u ≤ 1` (`Rectangle.boundaryIntegral_zero`) and
     shifting `[-R, c] × [-R, R]` left across the simple poles `{0, -1}` (with residues `u` and `-1`)
     when `1 ≤ u` (`Rectangle.residues`).
2. **Exact Vertical-Line Mellin–Cesàro Formulas & Master Shifted-Rectangle Bounds (`Section 2`)**:
   - `cesaroTwistedFullPsi_eq_vertical_integral` & `cesaroFullPsi_eq_vertical_integral`:
     interchanges `∑_{n ≥ 1} Λ(n) χ(n) n^{-s}` and `∫_{t ∈ ℝ}` on `Re(s) = c > 1` via
     `MeasureTheory.hasSum_integral_of_dominated_convergence`, yielding exact vertical-line
     representations of `cesaroTwistedFullPsi Y χ` and `cesaroFullPsi Y` with zero series-truncation
     remainder.
   - `norm_cesaroTwistedFullPsi_le_of_strip_logDeriv` &
     `abs_cesaroFullPsi_sub_half_sq_le_of_strip_logDeriv`:
     shifts the rectangle `[1 - δ, 1 + 1 / log Y] × [-T, T]` using `Rectangle.boundaryIntegral_zero`
     (for `χ ≠ 1`) and `Rectangle.residues` at `{1}` with residue `Y^2 / 2` (for `riemannZeta`),
     bounding all four edges + infinite vertical tails `|t| > T` cleanly without losing `log T` on
     the left vertical edge.
3. **Unconditional Polylogarithmic Bounds for `cesaroFullPsi`, `oddPrimeCountAP · 1 0`,
   `cesaroTwistedFullPsi`, and `nonExceptionalOddAPDiscrepancy` (`Section 3`)**:
   - `abs_cesaroFullPsi_sub_quad_le_polylog` & `abs_oddPrimeCountAP_one_sub_le_polylog`:
     unconditional computable polylogarithmic bounds for every `A : ℕ` across all `Y ≥ 1` and `X ≥ 2`.
   - `exists_exceptionalCharacter_cesaro_and_pointwise_polylog`:
     for every `B A : ℕ`, `X ≥ 2`, and `Q_star ≥ 2` with `(Q_star : ℝ) ≤ (1 + log X) ^ B`, produces
     the Page witness `(r, χ_exc)` (`5 ≤ r`, `χ_exc.IsPrimitive`, `χ_exc ^ 2 = 1`) and proves
     unconditional computable polylogarithmic bounds on both `‖cesaroTwistedFullPsi Y χ‖` and
     `|nonExceptionalOddAPDiscrepancy t q b χ_exc|` across all `q ∈ Icc 1 Q_star`, coprime `b < q`,
     and `t ∈ Icc 1 (X - 1)`.
-/

@[expose] public noncomputable section

namespace TruthMines.GoldbachConjecture

open Finset Filter MeasureTheory Metric
open TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical BigOperators Topology ArithmeticFunction.vonMangoldt

/-! ## 1. Exact Perron–Cesàro Vertical-Line Kernel Identity -/

/-- For positive real `u > 0`, `(u : ℂ) ^ w = Complex.exp (((Real.log u : ℝ) : ℂ) * w)`, which is
entire in `w : ℂ`. -/
lemma cpow_pos_real_eq_exp {u : ℝ} (hu : 0 < u) (w : ℂ) :
    (u : ℂ) ^ w = Complex.exp (((Real.log u : ℝ) : ℂ) * w) := by
  have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
  rw [Complex.cpow_def_of_ne_zero hu0, ← Complex.ofReal_log hu.le]

lemma differentiable_cpow_pos_real_add_one {u : ℝ} (hu : 0 < u) :
    Differentiable ℂ (fun z : ℂ => (u : ℂ) ^ (z + 1)) := by
  have heq : (fun z : ℂ => (u : ℂ) ^ (z + 1)) =
      fun z : ℂ => Complex.exp (((Real.log u : ℝ) : ℂ) * (z + 1)) := by
    funext z; exact cpow_pos_real_eq_exp hu (z + 1)
  rw [heq]
  fun_prop

lemma norm_cpow_pos_real {u : ℝ} (hu : 0 < u) (w : ℂ) :
    ‖(u : ℂ) ^ w‖ = u ^ w.re := by
  exact Complex.norm_cpow_eq_rpow_re_of_pos hu w

/-- The Perron–Cesàro kernel `K(u, z) = u^{z + 1} / (z (z + 1))`. -/
def perronCesaroKernel (u : ℝ) (z : ℂ) : ℂ :=
  (u : ℂ) ^ (z + 1) / (z * (z + 1))

private lemma differentiableAt_perronCesaroKernel {u : ℝ} (hu : 0 < u) {z : ℂ}
    (hz0 : z ≠ 0) (hz1 : z ≠ -1) :
    DifferentiableAt ℂ (perronCesaroKernel u) z := by
  unfold perronCesaroKernel
  have hden : z * (z + 1) ≠ 0 := mul_ne_zero hz0 (by intro h; apply hz1; linear_combination h)
  exact (differentiable_cpow_pos_real_add_one hu z).div
    (differentiableAt_id.mul (differentiableAt_id.add (differentiableAt_const 1))) hden

private lemma norm_xy_mul_add_one_ge_sq_add_sq {x t : ℝ} (hx : 0 ≤ x) :
    x ^ 2 + t ^ 2 ≤ ‖Rectangle.xy x t * (Rectangle.xy x t + 1)‖ := by
  rw [norm_mul]
  have hre1 : (Rectangle.xy x t).re = x := Rectangle.xy_re x t
  have him1 : (Rectangle.xy x t).im = t := Rectangle.xy_im x t
  have hre2 : (Rectangle.xy x t + 1).re = x + 1 := by simp [Rectangle.xy]
  have him2 : (Rectangle.xy x t + 1).im = t := by simp [Rectangle.xy]
  have hns1 : Complex.normSq (Rectangle.xy x t) = x ^ 2 + t ^ 2 := by
    rw [Complex.normSq_apply, hre1, him1]; ring
  have hns2 : Complex.normSq (Rectangle.xy x t + 1) = (x + 1) ^ 2 + t ^ 2 := by
    rw [Complex.normSq_apply, hre2, him2]; ring
  have hle_ns : Complex.normSq (Rectangle.xy x t) ≤ Complex.normSq (Rectangle.xy x t + 1) := by
    rw [hns1, hns2]; nlinarith
  have hle_norm : ‖Rectangle.xy x t‖ ≤ ‖Rectangle.xy x t + 1‖ := by
    rw [Complex.norm_def, Complex.norm_def]
    exact Real.sqrt_le_sqrt hle_ns
  calc
    x ^ 2 + t ^ 2 = Complex.normSq (Rectangle.xy x t) := hns1.symm
    _ = ‖Rectangle.xy x t‖ * ‖Rectangle.xy x t‖ := by rw [← sq, Complex.sq_norm]
    _ ≤ ‖Rectangle.xy x t‖ * ‖Rectangle.xy x t + 1‖ :=
          mul_le_mul_of_nonneg_left hle_norm (norm_nonneg _)

lemma norm_perronCesaroKernel_xy_le {u c t : ℝ} (hu : 0 < u) (hc : 0 < c) :
    ‖perronCesaroKernel u (Rectangle.xy c t)‖ ≤ u ^ (c + 1) / (c ^ 2 + t ^ 2) := by
  unfold perronCesaroKernel
  rw [norm_div, norm_cpow_pos_real hu]
  have hre : (Rectangle.xy c t + 1).re = c + 1 := by simp [Rectangle.xy]
  rw [hre]
  exact div_le_div_of_nonneg_left (Real.rpow_nonneg hu.le _)
    (by positivity : 0 < c ^ 2 + t ^ 2) (norm_xy_mul_add_one_ge_sq_add_sq hc.le)

lemma integrable_inv_sq_add_sq {c : ℝ} (hc : 0 < c) :
    Integrable (fun t : ℝ => (c ^ 2 + t ^ 2)⁻¹) volume := by
  have h1 : Integrable (fun t : ℝ => (c ^ 2)⁻¹ * (1 + (t / c) ^ 2)⁻¹) volume :=
    (integrable_inv_one_add_sq.comp_div hc.ne').const_mul (c ^ 2)⁻¹
  refine h1.congr (Eventually.of_forall fun t => ?_)
  dsimp only
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc.ne'
  have hden : c ^ 2 * (1 + (t / c) ^ 2) = c ^ 2 + t ^ 2 := by field_simp [hc.ne']
  rw [← mul_inv, hden]

lemma integrable_perronCesaroKernel_vertical {u c : ℝ} (hu : 0 < u) (hc : 0 < c) :
    Integrable (fun t : ℝ => perronCesaroKernel u (Rectangle.xy c t)) volume := by
  have hcont : Continuous (fun t : ℝ => perronCesaroKernel u (Rectangle.xy c t)) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have hz0 : Rectangle.xy c t ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp [Rectangle.xy] at this; linarith
    have hz1 : Rectangle.xy c t ≠ -1 := by
      intro h; have := congrArg Complex.re h; simp [Rectangle.xy] at this; linarith
    exact (differentiableAt_perronCesaroKernel hu hz0 hz1).continuousAt.comp
      (by unfold Rectangle.xy; fun_prop : Continuous (fun t : ℝ => Rectangle.xy c t)).continuousAt
  refine ((integrable_inv_sq_add_sq hc).const_mul (u ^ (c + 1))).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  simpa [div_eq_mul_inv] using norm_perronCesaroKernel_xy_le hu hc

/-- Case `0 < u ≤ 1`: shifting `[c, R] × [-R, R]` to `R → +∞` shows the vertical Perron–Cesàro
integral vanishes identically. -/
private lemma integral_perronCesaroKernel_eq_zero_of_le_one {u c : ℝ}
    (hu : 0 < u) (hu1 : u ≤ 1) (hc : 0 < c) :
    (∫ t : ℝ, perronCesaroKernel u (Rectangle.xy c t)) / (2 * Real.pi) = 0 := by
  set I_val : ℂ := (∫ t : ℝ, perronCesaroKernel u (Rectangle.xy c t)) / (2 * Real.pi)
  have htend1 : Tendsto
      (fun R : ℝ => Rectangle.verticalEdge (perronCesaroKernel u) c (-R) R) atTop (𝓝 I_val) := by
    unfold Rectangle.verticalEdge
    exact (MeasureTheory.intervalIntegral_tendsto_integral
      (integrable_perronCesaroKernel_vertical hu hc) tendsto_neg_atTop_atBot tendsto_id).div_const _
  have htend0 : Tendsto
      (fun R : ℝ => Rectangle.verticalEdge (perronCesaroKernel u) c (-R) R) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨max (c + 1) (4 / ε + 1), fun R hR => ?_⟩
    have hcR : c < R := by linarith [le_max_left (c + 1) (4 / ε + 1)]
    have hR_gt : 4 / ε < R := by linarith [le_max_right (c + 1) (4 / ε + 1)]
    have hR_pos : 0 < R := lt_trans hc hcR
    have hdiff : DifferentiableOn ℂ (perronCesaroKernel u) (Rectangle.closedRect c R (-R) R) := by
      intro z hz
      obtain ⟨hx, _⟩ := Complex.mem_reProdIm.mp hz
      rw [Set.uIcc_of_le hcR.le] at hx
      have hz_re : c ≤ z.re := hx.1
      have hz0 : z ≠ 0 := by intro h; rw [h] at hz_re; simp at hz_re; linarith
      have hz1 : z ≠ -1 := by intro h; rw [h] at hz_re; simp at hz_re; linarith
      exact (differentiableAt_perronCesaroKernel hu hz0 hz1).differentiableWithinAt
    have hrect0 := Rectangle.boundaryIntegral_zero hdiff
    unfold Rectangle.boundaryIntegral at hrect0
    have hve_eq : Rectangle.verticalEdge (perronCesaroKernel u) c (-R) R =
        Rectangle.verticalEdge (perronCesaroKernel u) R (-R) R +
          Rectangle.horizontalEdge (perronCesaroKernel u) (-R) c R -
          Rectangle.horizontalEdge (perronCesaroKernel u) R c R := by
      linear_combination -hrect0
    -- Bound the right vertical edge `x = R` (`‖·‖ ≤ 2 / (2 * π * R)`).
    have hright : ‖Rectangle.verticalEdge (perronCesaroKernel u) R (-R) R‖ ≤ 2 / (2 * Real.pi * R) := by
      unfold Rectangle.verticalEdge
      rw [norm_div, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
      have hint : ‖∫ t in (-R)..R, perronCesaroKernel u (Rectangle.xy R t)‖ ≤ (1 / R ^ 2) * |R - (-R)| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => ?_
        have h1 := norm_perronCesaroKernel_xy_le hu hR_pos (t := t)
        have hu_le1 : u ^ (R + 1) ≤ 1 := Real.rpow_le_one hu.le hu1 (by linarith)
        have hden : R ^ 2 ≤ R ^ 2 + t ^ 2 := by nlinarith
        calc
          ‖perronCesaroKernel u (Rectangle.xy R t)‖ ≤ u ^ (R + 1) / (R ^ 2 + t ^ 2) := h1
          _ ≤ 1 / R ^ 2 := div_le_div₀ zero_le_one hu_le1 (pow_pos hR_pos 2) hden
      have habs : |R - (-R)| = 2 * R := by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
      rw [habs] at hint
      have hsimp : (1 / R ^ 2) * (2 * R) / (2 * Real.pi) = 2 / (2 * Real.pi * R) := by
        field_simp [hR_pos.ne', Real.pi_pos.ne']
      exact (div_le_div_of_nonneg_right hint (by positivity)).trans_eq hsimp
    -- Bound horizontal edges `y = ±R` (`‖·‖ ≤ 1 / (2 * π * R)` each).
    have hhoriz : ∀ y : ℝ, |y| = R →
        ‖Rectangle.horizontalEdge (perronCesaroKernel u) y c R‖ ≤ 1 / (2 * Real.pi * R) := by
      intro y hy
      unfold Rectangle.horizontalEdge
      rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_mul, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      have hint : ‖∫ x in c..R, perronCesaroKernel u (Rectangle.xy x y)‖ ≤ (1 / R ^ 2) * |R - c| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
        rw [Set.uIoc_of_le hcR.le] at hx
        have hx_pos : 0 < x := lt_trans hc hx.1
        unfold perronCesaroKernel
        rw [norm_div, norm_cpow_pos_real hu, norm_mul]
        have hre : (Rectangle.xy x y + 1).re = x + 1 := by simp [Rectangle.xy]
        rw [hre]
        have hu_le1 : u ^ (x + 1) ≤ 1 := Real.rpow_le_one hu.le hu1 (by linarith)
        have him1 : R ≤ ‖Rectangle.xy x y‖ := by
          have := Complex.abs_im_le_norm (Rectangle.xy x y); simpa [Rectangle.xy, hy] using this
        have him2 : R ≤ ‖Rectangle.xy x y + 1‖ := by
          have := Complex.abs_im_le_norm (Rectangle.xy x y + 1); simpa [Rectangle.xy, hy] using this
        have hden : R ^ 2 ≤ ‖Rectangle.xy x y‖ * ‖Rectangle.xy x y + 1‖ := by
          rw [sq]; exact mul_le_mul him1 him2 hR_pos.le (norm_nonneg _)
        exact div_le_div₀ zero_le_one hu_le1 (pow_pos hR_pos 2) hden
      have habs : |R - c| ≤ R := by rw [abs_of_pos (sub_pos.mpr hcR)]; linarith
      have hint2 : ‖∫ x in c..R, perronCesaroKernel u (Rectangle.xy x y)‖ ≤ (1 / R ^ 2) * R :=
        hint.trans (mul_le_mul_of_nonneg_left habs (by positivity))
      have hsimp : (1 / R ^ 2) * R / (2 * Real.pi) = 1 / (2 * Real.pi * R) := by
        field_simp [hR_pos.ne', Real.pi_pos.ne']
      exact (div_le_div_of_nonneg_right hint2 (by positivity)).trans_eq hsimp
    rw [dist_zero_right, hve_eq]
    have htri :
        ‖Rectangle.verticalEdge (perronCesaroKernel u) R (-R) R +
            Rectangle.horizontalEdge (perronCesaroKernel u) (-R) c R -
            Rectangle.horizontalEdge (perronCesaroKernel u) R c R‖ ≤
          ‖Rectangle.verticalEdge (perronCesaroKernel u) R (-R) R‖ +
            ‖Rectangle.horizontalEdge (perronCesaroKernel u) (-R) c R‖ +
            ‖Rectangle.horizontalEdge (perronCesaroKernel u) R c R‖ := by
      calc
        _ ≤ ‖Rectangle.verticalEdge (perronCesaroKernel u) R (-R) R +
              Rectangle.horizontalEdge (perronCesaroKernel u) (-R) c R‖ +
            ‖Rectangle.horizontalEdge (perronCesaroKernel u) R c R‖ := norm_sub_le _ _
        _ ≤ _ := add_le_add (norm_add_le _ _) le_rfl
    have hbot := hhoriz (-R) (by rw [abs_neg, abs_of_pos hR_pos])
    have htop := hhoriz R (abs_of_pos hR_pos)
    have hsum : 2 / (2 * Real.pi * R) + 1 / (2 * Real.pi * R) + 1 / (2 * Real.pi * R) =
        4 / (2 * Real.pi * R) := by ring
    have hpi1 : 1 < 2 * Real.pi := by linarith [Real.two_le_pi]
    have hlt_ε : 4 / (2 * Real.pi * R) < ε := by
      have h1 : 4 / (2 * Real.pi * R) < 4 / (1 * R) :=
        div_lt_div_of_pos_left (by norm_num) (by positivity)
          (mul_lt_mul_of_pos_right hpi1 hR_pos)
      rw [one_mul] at h1
      exact lt_trans h1 ((div_lt_iff₀ hR_pos).mpr ((div_lt_iff₀ hε).mp hR_gt |>.trans_eq (mul_comm R ε)))
    linarith
  exact tendsto_nhds_unique htend1 htend0
/-- Case `1 ≤ u`: shifting `[-R, c] × [-R, R]` to `R → +∞` across the simple poles `{0, -1}`
(with residues `u` and `-1`) evaluates the vertical Perron–Cesàro integral to `u - 1`. -/
private lemma integral_perronCesaroKernel_eq_sub_one_of_one_le {u c : ℝ}
    (hu1 : 1 ≤ u) (hc : 0 < c) :
    (∫ t : ℝ, perronCesaroKernel u (Rectangle.xy c t)) / (2 * Real.pi) = ((u - 1 : ℝ) : ℂ) := by
  have hu : 0 < u := lt_of_lt_of_le zero_lt_one hu1
  set I_val : ℂ := (∫ t : ℝ, perronCesaroKernel u (Rectangle.xy c t)) / (2 * Real.pi)
  have htend1 : Tendsto
      (fun R : ℝ => Rectangle.verticalEdge (perronCesaroKernel u) c (-R) R) atTop (𝓝 I_val) := by
    unfold Rectangle.verticalEdge
    exact (MeasureTheory.intervalIntegral_tendsto_integral
      (integrable_perronCesaroKernel_vertical hu hc) tendsto_neg_atTop_atBot tendsto_id).div_const _
  have htend2 : Tendsto
      (fun R : ℝ => Rectangle.verticalEdge (perronCesaroKernel u) c (-R) R)
        atTop (𝓝 ((u - 1 : ℝ) : ℂ)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set B_num : ℝ := 4 + 4 * u ^ (c + 1)
    have hB_pos : 0 < B_num := by dsimp [B_num]; positivity
    refine ⟨max (max (c + 1) 3) (B_num / ε + 1), fun R hR => ?_⟩
    have hcR : c < R := by
      have := (le_max_left _ _).trans ((le_max_left _ _).trans hR); linarith
    have hR3 : 3 ≤ R := (le_max_right _ _).trans ((le_max_left _ _).trans hR)
    have hR_gt : B_num / ε < R := by linarith [(le_max_right _ _).trans hR]
    have hR_pos : 0 < R := by linarith
    have hnegR_lt_c : -R < c := by linarith
    let poles : Finset ℂ := {0, -1}
    let res : ℂ → ℂ := fun p => if p = 0 then (u : ℂ) else -1
    have h0_ne : (0 : ℂ) ≠ (-1 : ℂ) := by norm_num
    have hpoles_in : ∀ p ∈ poles, p ∈ Rectangle.innerRect (-R) c (-R) R := by
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp1
      · exact Complex.mem_reProdIm.mpr ⟨⟨by simp; linarith, by simp; linarith⟩,
          ⟨by simp; linarith, by simp; linarith⟩⟩
      · rw [Finset.mem_singleton.mp hp1]
        exact Complex.mem_reProdIm.mpr ⟨⟨by simp; linarith, by simp; linarith⟩,
          ⟨by simp; linarith, by simp; linarith⟩⟩
    have hdiff_off :
        DifferentiableOn ℂ (perronCesaroKernel u) (Rectangle.closedRect (-R) c (-R) R \ ↑poles) := by
      intro z hz
      have hz0 : z ≠ 0 := fun h => hz.2 (by simp [poles, h])
      have hz1 : z ≠ -1 := fun h => hz.2 (by simp [poles, h])
      exact (differentiableAt_perronCesaroKernel hu hz0 hz1).differentiableWithinAt
    have hres_lim : ∀ p ∈ poles,
        Tendsto (fun z => perronCesaroKernel u z * (z - p)) (𝓝[≠] p) (𝓝 (res p)) := by
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp1
      · simp only [res, ↓reduceIte, sub_zero]
        have hcont0 : ContinuousAt (fun z : ℂ => (u : ℂ) ^ (z + 1) / (z + 1)) 0 :=
          ((differentiable_cpow_pos_real_add_one hu 0).continuousAt).div
            (continuousAt_id.add continuousAt_const) (by norm_num)
        have ht0 : Tendsto (fun z : ℂ => (u : ℂ) ^ (z + 1) / (z + 1)) (𝓝 0) (𝓝 (u : ℂ)) := by
          simpa using hcont0.tendsto
        have ht : Tendsto (fun z : ℂ => (u : ℂ) ^ (z + 1) / (z + 1)) (𝓝[≠] 0) (𝓝 (u : ℂ)) :=
          tendsto_nhdsWithin_of_tendsto_nhds ht0
        refine ht.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
        unfold perronCesaroKernel
        field_simp [hz]
      · rw [Finset.mem_singleton.mp hp1]
        simp only [res, show (-1 : ℂ) ≠ 0 by norm_num, ↓reduceIte]
        have hcont1 : ContinuousAt (fun z : ℂ => (u : ℂ) ^ (z + 1) / z) (-1) :=
          ((differentiable_cpow_pos_real_add_one hu (-1)).continuousAt).div
            continuousAt_id (by norm_num)
        have ht1 : Tendsto (fun z : ℂ => (u : ℂ) ^ (z + 1) / z) (𝓝 (-1)) (𝓝 (-1 : ℂ)) := by
          simpa using hcont1.tendsto
        have ht : Tendsto (fun z : ℂ => (u : ℂ) ^ (z + 1) / z) (𝓝[≠] (-1)) (𝓝 (-1 : ℂ)) :=
          tendsto_nhdsWithin_of_tendsto_nhds ht1
        refine ht.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ -1)
        have hz1 : z + 1 ≠ 0 := by intro h; apply hz; linear_combination h
        unfold perronCesaroKernel
        have hsub : z - (-1 : ℂ) = z + 1 := by ring
        rw [hsub]
        field_simp [hz1]
    have hrect := Rectangle.residues hpoles_in hdiff_off hres_lim
    have hsum_res : ∑ p ∈ poles, res p = ((u - 1 : ℝ) : ℂ) := by
      dsimp [poles, res]
      rw [Finset.sum_pair h0_ne]
      simp [h0_ne.symm]; ring
    rw [hsum_res] at hrect
    unfold Rectangle.boundaryIntegral at hrect
    have hdiff_ve :
        Rectangle.verticalEdge (perronCesaroKernel u) c (-R) R - ((u - 1 : ℝ) : ℂ) =
          Rectangle.verticalEdge (perronCesaroKernel u) (-R) (-R) R -
            Rectangle.horizontalEdge (perronCesaroKernel u) (-R) (-R) c +
            Rectangle.horizontalEdge (perronCesaroKernel u) R (-R) c := by
      linear_combination hrect
    -- Left vertical edge `x = -R` (`-R + 1 ≤ 0`, so `u ^ (-R + 1) ≤ 1`, `‖·‖ ≤ 4 / (2 * π * R)`).
    have hleft :
        ‖Rectangle.verticalEdge (perronCesaroKernel u) (-R) (-R) R‖ ≤ 4 / (2 * Real.pi * R) := by
      unfold Rectangle.verticalEdge
      rw [norm_div, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
      have hint :
          ‖∫ t in (-R)..R, perronCesaroKernel u (Rectangle.xy (-R) t)‖ ≤
            (2 / R ^ 2) * |R - (-R)| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => ?_
        unfold perronCesaroKernel
        rw [norm_div, norm_cpow_pos_real hu, norm_mul]
        have hre : (Rectangle.xy (-R) t + 1).re = -R + 1 := by simp [Rectangle.xy]
        rw [hre]
        have hu_le1 : u ^ (-R + 1) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hu1 (by linarith)
        have hre1 : R ≤ ‖Rectangle.xy (-R) t‖ := by
          have := Complex.abs_re_le_norm (Rectangle.xy (-R) t)
          simpa [Rectangle.xy, abs_of_pos hR_pos] using this
        have hre2 : R / 2 ≤ ‖Rectangle.xy (-R) t + 1‖ := by
          have h := Complex.abs_re_le_norm (Rectangle.xy (-R) t + 1)
          have hr : |(Rectangle.xy (-R) t + 1).re| = R - 1 := by
            simp only [Rectangle.xy, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
              Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero,
              add_zero, Complex.one_re]
            rw [abs_of_neg (by linarith)]; ring
          rw [hr] at h; linarith
        have hden : R ^ 2 / 2 ≤ ‖Rectangle.xy (-R) t‖ * ‖Rectangle.xy (-R) t + 1‖ := by
          have hm := mul_le_mul hre1 hre2 (by positivity) (norm_nonneg _)
          linarith [show R * (R / 2) = R ^ 2 / 2 by ring]
        calc
          u ^ (-R + 1) / (‖Rectangle.xy (-R) t‖ * ‖Rectangle.xy (-R) t + 1‖)
              ≤ 1 / (R ^ 2 / 2) := div_le_div₀ zero_le_one hu_le1 (by positivity) hden
          _ = 2 / R ^ 2 := by field_simp [hR_pos.ne']
      have habs : |R - (-R)| = 2 * R := by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
      rw [habs] at hint
      have hsimp : (2 / R ^ 2) * (2 * R) / (2 * Real.pi) = 4 / (2 * Real.pi * R) := by
        field_simp [hR_pos.ne', Real.pi_pos.ne']; ring
      exact (div_le_div_of_nonneg_right hint (by positivity)).trans_eq hsimp
    -- Horizontal edges `y = ±R`, `x ∈ [-R, c]` (`u ^ (x + 1) ≤ u ^ (c + 1)`, length `c + R ≤ 2 * R`).
    have hhoriz : ∀ y : ℝ, |y| = R →
        ‖Rectangle.horizontalEdge (perronCesaroKernel u) y (-R) c‖ ≤
          (2 * u ^ (c + 1)) / (2 * Real.pi * R) := by
      intro y hy
      unfold Rectangle.horizontalEdge
      rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_mul, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      have hint :
          ‖∫ x in (-R)..c, perronCesaroKernel u (Rectangle.xy x y)‖ ≤
            (u ^ (c + 1) / R ^ 2) * |c - (-R)| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
        rw [Set.uIoc_of_le hnegR_lt_c.le] at hx
        unfold perronCesaroKernel
        rw [norm_div, norm_cpow_pos_real hu, norm_mul]
        have hre : (Rectangle.xy x y + 1).re = x + 1 := by simp [Rectangle.xy]
        rw [hre]
        have hu_le : u ^ (x + 1) ≤ u ^ (c + 1) :=
          Real.rpow_le_rpow_of_exponent_le hu1 (by linarith [hx.2])
        have him1 : R ≤ ‖Rectangle.xy x y‖ := by
          have := Complex.abs_im_le_norm (Rectangle.xy x y); simpa [Rectangle.xy, hy] using this
        have him2 : R ≤ ‖Rectangle.xy x y + 1‖ := by
          have := Complex.abs_im_le_norm (Rectangle.xy x y + 1); simpa [Rectangle.xy, hy] using this
        have hden : R ^ 2 ≤ ‖Rectangle.xy x y‖ * ‖Rectangle.xy x y + 1‖ := by
          rw [sq]; exact mul_le_mul him1 him2 hR_pos.le (norm_nonneg _)
        exact div_le_div₀ (Real.rpow_nonneg hu.le _) hu_le (pow_pos hR_pos 2) hden
      have habs : |c - (-R)| ≤ 2 * R := by
        rw [abs_of_pos (sub_pos.mpr hnegR_lt_c)]; linarith
      have hint2 :
          ‖∫ x in (-R)..c, perronCesaroKernel u (Rectangle.xy x y)‖ ≤
            (u ^ (c + 1) / R ^ 2) * (2 * R) :=
        hint.trans (mul_le_mul_of_nonneg_left habs (by positivity))
      have hsimp : (u ^ (c + 1) / R ^ 2) * (2 * R) / (2 * Real.pi) =
          (2 * u ^ (c + 1)) / (2 * Real.pi * R) := by
        field_simp [hR_pos.ne', Real.pi_pos.ne']
      exact (div_le_div_of_nonneg_right hint2 (by positivity)).trans_eq hsimp
    rw [dist_eq_norm, hdiff_ve]
    have htri :
        ‖Rectangle.verticalEdge (perronCesaroKernel u) (-R) (-R) R -
            Rectangle.horizontalEdge (perronCesaroKernel u) (-R) (-R) c +
            Rectangle.horizontalEdge (perronCesaroKernel u) R (-R) c‖ ≤
          ‖Rectangle.verticalEdge (perronCesaroKernel u) (-R) (-R) R‖ +
            ‖Rectangle.horizontalEdge (perronCesaroKernel u) (-R) (-R) c‖ +
            ‖Rectangle.horizontalEdge (perronCesaroKernel u) R (-R) c‖ := by
      calc
        _ ≤ ‖Rectangle.verticalEdge (perronCesaroKernel u) (-R) (-R) R -
              Rectangle.horizontalEdge (perronCesaroKernel u) (-R) (-R) c‖ +
            ‖Rectangle.horizontalEdge (perronCesaroKernel u) R (-R) c‖ := norm_add_le _ _
        _ ≤ _ := add_le_add (norm_sub_le _ _) le_rfl
    have hbot := hhoriz (-R) (by rw [abs_neg, abs_of_pos hR_pos])
    have htop := hhoriz R (abs_of_pos hR_pos)
    have hsum :
        4 / (2 * Real.pi * R) + (2 * u ^ (c + 1)) / (2 * Real.pi * R) +
          (2 * u ^ (c + 1)) / (2 * Real.pi * R) = B_num / (2 * Real.pi * R) := by
      dsimp [B_num]; ring
    have hpi1 : 1 < 2 * Real.pi := by linarith [Real.two_le_pi]
    have hlt_ε : B_num / (2 * Real.pi * R) < ε := by
      have h1 : B_num / (2 * Real.pi * R) < B_num / (1 * R) :=
        div_lt_div_of_pos_left hB_pos (by positivity) (mul_lt_mul_of_pos_right hpi1 hR_pos)
      rw [one_mul] at h1
      exact lt_trans h1
        ((div_lt_iff₀ hR_pos).mpr ((div_lt_iff₀ hε).mp hR_gt |>.trans_eq (mul_comm R ε)))
    linarith
  exact tendsto_nhds_unique htend1 htend2

/-- **Exact Perron–Cesàro Vertical-Line Kernel Identity**:
for every `c > 0` and every `u > 0`,
`(∫ t : ℝ, (u : ℂ) ^ (c + t * I + 1) / ((c + t * I) * (c + t * I + 1))) / (2 * π) = max(u - 1, 0)`. -/
theorem integral_perronCesaroKernel_vertical {u c : ℝ} (hu : 0 < u) (hc : 0 < c) :
    (∫ t : ℝ, perronCesaroKernel u (Rectangle.xy c t)) / (2 * Real.pi) =
      ((max (u - 1) 0 : ℝ) : ℂ) := by
  by_cases hu1 : u ≤ 1
  · rw [max_eq_right (by linarith : u - 1 ≤ 0), Complex.ofReal_zero]
    exact integral_perronCesaroKernel_eq_zero_of_le_one hu hu1 hc
  · push Not at hu1
    rw [max_eq_left (by linarith : 0 ≤ u - 1)]
    exact integral_perronCesaroKernel_eq_sub_one_of_one_le hu1.le hc

/-! ## 2. Exact Vertical-Line Mellin–Cesàro Formulas & Master Shifted-Rectangle Bounds -/

private lemma cpow_div_nat_cpow_eq_mul_div_cpow {Y n : ℕ} (hY : 1 ≤ Y) (hn : 1 ≤ n) (z : ℂ) :
    (Y : ℂ) ^ (z + 1) / (n : ℂ) ^ z =
      (n : ℂ) * (((Y : ℝ) / (n : ℝ) : ℝ) : ℂ) ^ (z + 1) := by
  have hY_pos : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.mpr hY
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdiv_pos : 0 < (Y : ℝ) / (n : ℝ) := div_pos hY_pos hn_pos
  have hY_cast : (Y : ℂ) = ((Y : ℝ) : ℂ) := (Complex.ofReal_natCast Y).symm
  have hn_cast : (n : ℂ) = ((n : ℝ) : ℂ) := (Complex.ofReal_natCast n).symm
  rw [hY_cast, hn_cast, cpow_pos_real_eq_exp hY_pos (z + 1), cpow_pos_real_eq_exp hn_pos z,
    cpow_pos_real_eq_exp hdiv_pos (z + 1), ← Complex.exp_sub]
  have hn_exp : ((n : ℝ) : ℂ) = Complex.exp ((Real.log (n : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log hn_pos]
  rw [hn_exp, ← Complex.exp_add, Real.log_div hY_pos.ne' hn_pos.ne']
  congr 1
  push_cast; ring

/-- **Exact Vertical-Line Representation of `cesaroTwistedFullPsi Y χ` on `Re(s) = c > 1`**:
for every `Y ≥ 1`, `c > 1`, `q ≥ 1` (`[NeZero q]`), and `χ : DirichletCharacter ℂ q`,
`cesaroTwistedFullPsi Y χ` equals the full vertical Perron–Cesàro integral of
`(-deriv (LFunction χ) / LFunction χ) * perronCesaroKernel Y` along `Re(s) = c`. -/
theorem cesaroTwistedFullPsi_eq_vertical_integral {Y : ℕ} (hY : 1 ≤ Y) {c : ℝ} (hc : 1 < c)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    Integrable (fun t : ℝ =>
      (-deriv (DirichletCharacter.LFunction χ) (Rectangle.xy c t) /
          DirichletCharacter.LFunction χ (Rectangle.xy c t)) *
        perronCesaroKernel (Y : ℝ) (Rectangle.xy c t)) volume ∧
    cesaroTwistedFullPsi Y χ =
      (∫ t : ℝ,
        (-deriv (DirichletCharacter.LFunction χ) (Rectangle.xy c t) /
            DirichletCharacter.LFunction χ (Rectangle.xy c t)) *
          perronCesaroKernel (Y : ℝ) (Rectangle.xy c t)) / (2 * Real.pi) := by
  have hc0 : 0 < c := lt_trans zero_lt_one hc
  have hY_pos : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.mpr hY
  let g : ℕ → ℂ := (fun n : ℕ => χ (n : ZMod q)) * (fun n : ℕ => (Λ n : ℂ))
  let F : ℕ → ℝ → ℂ := fun n t =>
    LSeries.term g (Rectangle.xy c t) n * perronCesaroKernel (Y : ℝ) (Rectangle.xy c t)
  let f : ℝ → ℂ := fun t =>
    (-deriv (DirichletCharacter.LFunction χ) (Rectangle.xy c t) /
        DirichletCharacter.LFunction χ (Rectangle.xy c t)) *
      perronCesaroKernel (Y : ℝ) (Rectangle.xy c t)
  let bound : ℕ → ℝ → ℝ := fun n t =>
    ‖LSeries.term (fun m : ℕ => (Λ m : ℂ)) (c : ℂ) n‖ *
      ((Y : ℝ) ^ (c + 1) * ((c ^ 2 + t ^ 2)⁻¹))
  have hΛ_sum : Summable (fun n : ℕ => ‖LSeries.term (fun m : ℕ => (Λ m : ℂ)) (c : ℂ) n‖) :=
    (ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa : 1 < (c : ℂ).re)).norm
  have hterm_le : ∀ (n : ℕ) (t : ℝ),
      ‖LSeries.term g (Rectangle.xy c t) n‖ ≤ ‖LSeries.term (fun m : ℕ => (Λ m : ℂ)) (c : ℂ) n‖ := by
    intro n t
    rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
    simp only [Rectangle.xy_re, Complex.ofReal_re]
    split_ifs with hn0
    · exact le_rfl
    · refine div_le_div_of_nonneg_right ?_ (by positivity)
      dsimp [g]; rw [norm_mul]
      calc
        ‖χ (n : ZMod q)‖ * ‖(Λ n : ℂ)‖ ≤ 1 * ‖(Λ n : ℂ)‖ :=
          mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one χ n) (norm_nonneg _)
        _ = ‖(Λ n : ℂ)‖ := one_mul _
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) volume := by
    intro n
    have hcont_term : Continuous (fun t : ℝ => LSeries.term g (Rectangle.xy c t) n) := by
      by_cases hn0 : n = 0
      · subst hn0; simp [LSeries.term_zero]; exact continuous_const
      · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        have heq : (fun t : ℝ => LSeries.term g (Rectangle.xy c t) n) = fun t : ℝ =>
            g n * Complex.exp (-(((Real.log (n : ℝ) : ℝ) : ℂ) * Rectangle.xy c t)) := by
          funext t
          rw [LSeries.term_of_ne_zero hn0, show (n : ℂ) = ((n : ℝ) : ℂ) from (Complex.ofReal_natCast n).symm,
            cpow_pos_real_eq_exp hn_pos, div_eq_mul_inv, ← Complex.exp_neg]
        rw [heq]; unfold Rectangle.xy; fun_prop
    have hcont_K : Continuous (fun t : ℝ => perronCesaroKernel (Y : ℝ) (Rectangle.xy c t)) := by
      refine continuous_iff_continuousAt.mpr fun t => ?_
      have hz0 : Rectangle.xy c t ≠ 0 := by intro h; have := congrArg Complex.re h; simp [Rectangle.xy] at this; linarith
      have hz1 : Rectangle.xy c t ≠ -1 := by intro h; have := congrArg Complex.re h; simp [Rectangle.xy] at this; linarith
      exact (differentiableAt_perronCesaroKernel hY_pos hz0 hz1).continuousAt.comp
        (by unfold Rectangle.xy; fun_prop : Continuous (fun t : ℝ => Rectangle.xy c t)).continuousAt
    exact (hcont_term.mul hcont_K).aestronglyMeasurable
  have hF_bound : ∀ n : ℕ, ∀ᵐ t : ℝ ∂volume, ‖F n t‖ ≤ bound n t := by
    intro n; refine Eventually.of_forall fun t => ?_
    dsimp [F, bound]; rw [norm_mul]
    exact mul_le_mul (hterm_le n t)
      (by simpa [div_eq_mul_inv] using norm_perronCesaroKernel_xy_le hY_pos hc0 (t := t))
      (norm_nonneg _) (norm_nonneg _)
  have hbound_sum : ∀ᵐ t : ℝ ∂volume, Summable (fun n : ℕ => bound n t) :=
    Eventually.of_forall fun t => hΛ_sum.mul_right _
  have hbound_int : Integrable (fun t : ℝ => ∑' n : ℕ, bound n t) volume := by
    have heq : (fun t : ℝ => ∑' n : ℕ, bound n t) = fun t : ℝ =>
        ((∑' n : ℕ, ‖LSeries.term (fun m : ℕ => (Λ m : ℂ)) (c : ℂ) n‖) * (Y : ℝ) ^ (c + 1)) *
          (c ^ 2 + t ^ 2)⁻¹ := by
      funext t; dsimp [bound]; rw [tsum_mul_right]; ring
    rw [heq]
    exact (integrable_inv_sq_add_sq hc0).const_mul _
  have hhasSum_pt : ∀ t : ℝ, HasSum (fun n : ℕ => F n t) (f t) := by
    intro t
    have hre_t : 1 < (Rectangle.xy c t).re := by simpa using hc
    have hsum_g : HasSum (fun n : ℕ => LSeries.term g (Rectangle.xy c t) n) (LSeries g (Rectangle.xy c t)) :=
      (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hre_t).hasSum
    have hlogD : LSeries g (Rectangle.xy c t) =
        -deriv (DirichletCharacter.LFunction χ) (Rectangle.xy c t) /
          DirichletCharacter.LFunction χ (Rectangle.xy c t) := by
      rw [DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hre_t,
        DirichletCharacter.LFunction_eq_LSeries χ hre_t]
      exact DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hre_t
    dsimp [F, f]
    rw [← hlogD]
    exact hsum_g.mul_right _
  -- Integrability of `f` follows from dominated convergence by `∑' n, bound n t`.
  have hf_int : Integrable f volume := by
    have hf_meas : AEStronglyMeasurable f volume :=
      aestronglyMeasurable_of_tendsto_ae atTop
        (fun N => (Finset.range N).aestronglyMeasurable_fun_sum fun n _ => hF_meas n)
        (Eventually.of_forall fun t => (hhasSum_pt t).tendsto_sum_nat)
    refine hbound_int.mono' hf_meas (Eventually.of_forall fun t => ?_)
    have hts : f t = ∑' n : ℕ, F n t := (hhasSum_pt t).tsum_eq.symm
    rw [hts]
    have hsum_F_norm : Summable (fun n : ℕ => ‖F n t‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun n => by
          dsimp [F, bound]; rw [norm_mul]
          exact mul_le_mul (hterm_le n t)
            (by simpa [div_eq_mul_inv] using norm_perronCesaroKernel_xy_le hY_pos hc0 (t := t))
            (norm_nonneg _) (norm_nonneg _))
        (hΛ_sum.mul_right _)
    exact (norm_tsum_le_tsum_norm hsum_F_norm).trans
      (Summable.tsum_le_tsum
        (fun n => by
          dsimp [F, bound]; rw [norm_mul]
          exact mul_le_mul (hterm_le n t)
            (by simpa [div_eq_mul_inv] using norm_perronCesaroKernel_xy_le hY_pos hc0 (t := t))
            (norm_nonneg _) (norm_nonneg _))
        hsum_F_norm (hΛ_sum.mul_right _))
  refine ⟨hf_int, ?_⟩
  have hhasSum_int : HasSum (fun n : ℕ => ∫ t : ℝ, F n t) (∫ t : ℝ, f t) :=
    MeasureTheory.hasSum_integral_of_dominated_convergence bound hF_meas hF_bound hbound_sum
      hbound_int (Eventually.of_forall hhasSum_pt)
  have hhasSum_div :
      HasSum (fun n : ℕ => (∫ t : ℝ, F n t) / (2 * Real.pi)) ((∫ t : ℝ, f t) / (2 * Real.pi)) := by
    simpa only [div_eq_mul_inv] using hhasSum_int.mul_right ((2 * (Real.pi : ℂ))⁻¹)
  -- Evaluate each term `(∫ t : ℝ, F n t) / (2 * π)` via `integral_perronCesaroKernel_vertical`.
  have hterm_eval : ∀ n : ℕ,
      (∫ t : ℝ, F n t) / (2 * Real.pi) =
        if n ∈ Icc 1 (Y - 1) then
          (((Y - n : ℕ) : ℝ) : ℂ) * (Λ n : ℂ) * χ (n : ZMod q)
        else 0 := by
    intro n
    by_cases hn0 : n = 0
    · subst hn0
      have h0 : (0 : ℕ) ∉ Icc 1 (Y - 1) := by simp
      simp only [h0, ↓reduceIte, F, LSeries.term_zero, zero_mul, integral_zero, zero_div]
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hu_pos : 0 < (Y : ℝ) / (n : ℝ) := div_pos hY_pos hn_pos
      have hF_eq : (fun t : ℝ => F n t) = fun t : ℝ =>
          (g n * (n : ℂ)) * perronCesaroKernel ((Y : ℝ) / (n : ℝ)) (Rectangle.xy c t) := by
        funext t
        dsimp [F, perronCesaroKernel]
        rw [LSeries.term_of_ne_zero hn0]
        have hpow := cpow_div_nat_cpow_eq_mul_div_cpow hY hn1 (Rectangle.xy c t)
        calc
          (g n / (n : ℂ) ^ Rectangle.xy c t) *
              ((Y : ℂ) ^ (Rectangle.xy c t + 1) / (Rectangle.xy c t * (Rectangle.xy c t + 1)))
              = g n * ((Y : ℂ) ^ (Rectangle.xy c t + 1) / (n : ℂ) ^ Rectangle.xy c t) /
                  (Rectangle.xy c t * (Rectangle.xy c t + 1)) := by ring
          _ = (g n * (n : ℂ)) *
                ((((Y : ℝ) / (n : ℝ) : ℝ) : ℂ) ^ (Rectangle.xy c t + 1) /
                  (Rectangle.xy c t * (Rectangle.xy c t + 1))) := by rw [hpow]; ring
      rw [hF_eq, integral_const_mul, mul_div_assoc,
        integral_perronCesaroKernel_vertical hu_pos hc0]
      by_cases hmem : n ∈ Icc 1 (Y - 1)
      · simp only [hmem, ↓reduceIte]
        have hn_lt_Y : n < Y := by have := (mem_Icc.mp hmem).2; omega
        have hge1 : 1 ≤ (Y : ℝ) / (n : ℝ) :=
          (one_le_div hn_pos).mpr (Nat.cast_le.mpr hn_lt_Y.le)
        rw [max_eq_left (sub_nonneg.mpr hge1)]
        have hsub : (n : ℝ) * ((Y : ℝ) / (n : ℝ) - 1) = ((Y - n : ℕ) : ℝ) := by
          rw [Nat.cast_sub hn_lt_Y.le]; field_simp [hn_pos.ne']
        dsimp [g]
        have hcast : (n : ℂ) * (((Y : ℝ) / (n : ℝ) - 1 : ℝ) : ℂ) = (((Y - n : ℕ) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, hsub]
        calc
          ((χ (n : ZMod q) * (Λ n : ℂ)) * (n : ℂ)) * (((Y : ℝ) / (n : ℝ) - 1 : ℝ) : ℂ)
              = ((n : ℂ) * (((Y : ℝ) / (n : ℝ) - 1 : ℝ) : ℂ)) * (Λ n : ℂ) * χ (n : ZMod q) := by ring
          _ = (((Y - n : ℕ) : ℝ) : ℂ) * (Λ n : ℂ) * χ (n : ZMod q) := by rw [hcast]
      · simp only [hmem, ↓reduceIte]
        have hY_le_n : Y ≤ n := by
          by_contra hlt; push Not at hlt
          exact hmem (mem_Icc.mpr ⟨hn1, by omega⟩)
        have hle1 : (Y : ℝ) / (n : ℝ) ≤ 1 :=
          (div_le_one hn_pos).mpr (Nat.cast_le.mpr hY_le_n)
        rw [max_eq_right (by linarith : (Y : ℝ) / (n : ℝ) - 1 ≤ 0),
          Complex.ofReal_zero, mul_zero]
  have hhasSum_fin :
      HasSum (fun n : ℕ => (∫ t : ℝ, F n t) / (2 * Real.pi)) (cesaroTwistedFullPsi Y χ) := by
    let term_fin : ℕ → ℂ := fun n =>
      if n ∈ Icc 1 (Y - 1) then
        (((Y - n : ℕ) : ℝ) : ℂ) * (Λ n : ℂ) * χ (n : ZMod q)
      else 0
    have hsum_eq : ∑ n ∈ Icc 1 (Y - 1), term_fin n = cesaroTwistedFullPsi Y χ := by
      unfold cesaroTwistedFullPsi
      refine sum_congr rfl fun n hn => ?_
      dsimp [term_fin]; split_ifs; rfl
    have hhs : HasSum term_fin (cesaroTwistedFullPsi Y χ) := by
      rw [← hsum_eq]
      refine hasSum_sum_of_ne_finset_zero fun n hn => ?_
      dsimp [term_fin]; split_ifs; rfl
    rwa [show term_fin = fun n : ℕ => (∫ t : ℝ, F n t) / (2 * Real.pi) from
      funext fun n => (hterm_eval n).symm] at hhs
  exact hhasSum_fin.unique hhasSum_div
/-- **Exact Vertical-Line Representation of `cesaroFullPsi Y` on `Re(s) = c > 1`**:
immediate `q = 1, χ = 1` specialization of `cesaroTwistedFullPsi_eq_vertical_integral` via
`DirichletCharacter.LFunction_modOne_eq`. -/
theorem cesaroFullPsi_eq_vertical_integral {Y : ℕ} (hY : 1 ≤ Y) {c : ℝ} (hc : 1 < c) :
    Integrable (fun t : ℝ =>
      (-deriv riemannZeta (Rectangle.xy c t) / riemannZeta (Rectangle.xy c t)) *
        perronCesaroKernel (Y : ℝ) (Rectangle.xy c t)) volume ∧
    ((cesaroFullPsi Y : ℝ) : ℂ) =
      (∫ t : ℝ,
        (-deriv riemannZeta (Rectangle.xy c t) / riemannZeta (Rectangle.xy c t)) *
          perronCesaroKernel (Y : ℝ) (Rectangle.xy c t)) / (2 * Real.pi) := by
  have h1 := cesaroTwistedFullPsi_eq_vertical_integral hY hc (1 : DirichletCharacter ℂ 1)
  rw [DirichletCharacter.LFunction_modOne_eq] at h1
  have hces_eq : cesaroTwistedFullPsi Y (1 : DirichletCharacter ℂ 1) =
      ((cesaroFullPsi Y : ℝ) : ℂ) := by
    unfold cesaroTwistedFullPsi cesaroFullPsi
    rw [Complex.ofReal_sum]
    refine sum_congr rfl fun n _ => ?_
    have hu : IsUnit (n : ZMod 1) := isUnit_of_subsingleton _
    rw [MulChar.one_apply hu, mul_one, Complex.ofReal_mul]
  rwa [hces_eq] at h1

private lemma integrableOn_compl_Ioc_inv_sq {T : ℝ} (hT : 0 < T) :
    IntegrableOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.Ioc (-T) T)ᶜ ∧
      ∫ t in (Set.Ioc (-T) T)ᶜ, (t ^ 2)⁻¹ = 2 / T := by
  have hcompl : (Set.Ioc (-T) T)ᶜ = Set.Iic (-T) ∪ Set.Ioi T := by
    ext x; simp only [Set.mem_compl_iff, Set.mem_Ioc, Set.mem_union, Set.mem_Iic, Set.mem_Ioi]
    constructor
    · intro h; by_cases hx : x ≤ -T; exact Or.inl hx
      push Not at h hx; exact Or.inr (h hx)
    · rintro (hx | hx) ⟨h1, h2⟩ <;> linarith
  have hdisj : Disjoint (Set.Iic (-T)) (Set.Ioi T) := by
    rw [Set.disjoint_left]; intro x hx1 hx2
    simp only [Set.mem_Iic, Set.mem_Ioi] at hx1 hx2; linarith
  have heq_Ioi : Set.EqOn (fun t : ℝ => (t ^ 2)⁻¹) (fun t : ℝ => t ^ (-2 : ℝ)) (Set.Ioi T) := by
    intro t ht; dsimp only; have ht0 : 0 < t := lt_trans hT ht
    rw [Real.rpow_neg ht0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hint_Ioi : IntegrableOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.Ioi T) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hT).congr_fun
      heq_Ioi.symm measurableSet_Ioi
  have hval_Ioi : ∫ t in Set.Ioi T, (t ^ 2)⁻¹ = T⁻¹ := by
    rw [setIntegral_congr_fun measurableSet_Ioi heq_Ioi,
      integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hT]
    have h1 : (-2 : ℝ) + 1 = -1 := by norm_num
    rw [h1, Real.rpow_neg_one]; field_simp [hT.ne']
  have hint_Iio : IntegrableOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.Iio (-T)) := by
    simpa [neg_neg] using hint_Ioi.comp_neg
  have hint_Iic : IntegrableOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.Iic (-T)) :=
    hint_Iio.congr_set_ae Iio_ae_eq_Iic.symm
  have hval_Iic : ∫ t in Set.Iic (-T), (t ^ 2)⁻¹ = T⁻¹ := by
    have h := integral_comp_neg_Iic (-T) (fun t : ℝ => (t ^ 2)⁻¹)
    simp only [neg_sq, neg_neg] at h
    exact h.trans hval_Ioi
  rw [hcompl]
  refine ⟨hint_Iic.union hint_Ioi, ?_⟩
  rw [setIntegral_union hdisj measurableSet_Ioi hint_Iic hint_Ioi, hval_Iic, hval_Ioi]
  field_simp [hT.ne']; ring

/-- Infinite vertical-tail bound on `c = 1 + 1 / Real.log Y` (`Y ≥ 3`, `T > 0`):
for every Dirichlet character `χ` (including `χ = 1` mod `1`, i.e. `riemannZeta`), the difference
between the full vertical integral on `Re(s) = c` and `Rectangle.verticalEdge · c (-T) T` has norm at
most `6 * Y^2 * (1 + log Y) / T`. -/
private lemma norm_cesaro_vertical_tail_le {Y : ℕ} (hY : 3 ≤ Y) {T : ℝ} (hT : 0 < T)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    let c : ℝ := 1 + 1 / Real.log (Y : ℝ)
    let f : ℂ → ℂ := fun z =>
      (-deriv (DirichletCharacter.LFunction χ) z / DirichletCharacter.LFunction χ z) *
        perronCesaroKernel (Y : ℝ) z
    ‖(∫ t : ℝ, f (Rectangle.xy c t)) / (2 * Real.pi) - Rectangle.verticalEdge f c (-T) T‖ ≤
      6 * (Y : ℝ) ^ 2 * (1 + Real.log (Y : ℝ)) / T := by
  intro c f
  have hY1 : 1 ≤ Y := by omega
  have hY_pos : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.mpr hY1
  have hlogY_gt1 : 1 < Real.log (Y : ℝ) := by
    have he : Real.exp 1 < (Y : ℝ) := lt_of_lt_of_le (Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < 3))
      (by exact_mod_cast hY : (3 : ℝ) ≤ (Y : ℝ))
    have hl := Real.log_lt_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at hl
  have hlogY_pos : 0 < Real.log (Y : ℝ) := lt_trans zero_lt_one hlogY_gt1
  have hc_gt1 : 1 < c := by dsimp [c]; linarith [div_pos zero_lt_one hlogY_pos]
  have hc_pos : 0 < c := lt_trans zero_lt_one hc_gt1
  have hf_int : Integrable (fun t : ℝ => f (Rectangle.xy c t)) volume :=
    (cesaroTwistedFullPsi_eq_vertical_integral hY1 hc_gt1 χ).1
  have hYc : (Y : ℝ) ^ (c + 1) ≤ 3 * (Y : ℝ) ^ 2 := by
    rw [Real.rpow_def_of_pos hY_pos]
    have hexp_arg : Real.log (Y : ℝ) * (c + 1) = 1 + 2 * Real.log (Y : ℝ) := by
      dsimp [c]; field_simp [hlogY_pos.ne']; ring
    rw [hexp_arg, Real.exp_add,
      show (2 : ℝ) * Real.log (Y : ℝ) = ((2 : ℕ) : ℝ) * Real.log (Y : ℝ) by norm_num,
      Real.exp_nat_mul, Real.exp_log hY_pos]
    have he3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    exact mul_le_mul_of_nonneg_right he3 (sq_nonneg _)
  have hdiff : (∫ t : ℝ, f (Rectangle.xy c t)) / (2 * Real.pi) - Rectangle.verticalEdge f c (-T) T =
      (∫ t in (Set.Ioc (-T) T)ᶜ, f (Rectangle.xy c t)) / (2 * Real.pi) := by
    unfold Rectangle.verticalEdge
    rw [← sub_div, intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
    have hsplit := MeasureTheory.integral_add_compl (s := Set.Ioc (-T) T) measurableSet_Ioc hf_int
    congr 1; linear_combination -hsplit
  rw [hdiff, norm_div, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  set C_tail : ℝ := ((15 / 8 : ℝ) * (1 + Real.log (Y : ℝ))) * (3 * (Y : ℝ) ^ 2)
  obtain ⟨hint_sq, hval_sq⟩ := integrableOn_compl_Ioc_inv_sq hT
  have hpt : ∀ᵐ t : ℝ ∂volume.restrict (Set.Ioc (-T) T)ᶜ,
      ‖f (Rectangle.xy c t)‖ ≤ C_tail * (t ^ 2)⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc.compl] with t ht
    have ht_abs : T ≤ |t| := by
      simp only [Set.mem_compl_iff, Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
      rcases ht with ht1 | ht2
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_pos (lt_trans hT ht2)]; exact ht2.le
    have ht2_pos : 0 < t ^ 2 := by
      have : T ^ 2 ≤ |t| ^ 2 := pow_le_pow_left₀ hT.le ht_abs 2
      rw [sq_abs] at this; linarith [pow_pos hT 2]
    dsimp [f]; rw [norm_mul, neg_div, norm_neg]
    have hre_t : 1 < (Rectangle.xy c t).re := by simpa using hc_gt1
    have hL := norm_logDeriv_LFunction_le_of_one_lt_re χ hre_t
    have hsub_c : (Rectangle.xy c t).re - 1 = 1 / Real.log (Y : ℝ) := by dsimp [c]; simp
    have hinv_c : 1 / ((Rectangle.xy c t).re - 1) = Real.log (Y : ℝ) := by
      rw [hsub_c, one_div_one_div]
    rw [hinv_c] at hL
    have hK := norm_perronCesaroKernel_xy_le hY_pos hc_pos (t := t)
    have hK2 : ‖perronCesaroKernel (Y : ℝ) (Rectangle.xy c t)‖ ≤ (3 * (Y : ℝ) ^ 2) * (t ^ 2)⁻¹ := by
      refine hK.trans ?_
      rw [← div_eq_mul_inv]
      exact div_le_div₀ (by positivity) hYc ht2_pos (by nlinarith)
    calc
      ‖deriv (DirichletCharacter.LFunction χ) (Rectangle.xy c t) /
            DirichletCharacter.LFunction χ (Rectangle.xy c t)‖ *
          ‖perronCesaroKernel (Y : ℝ) (Rectangle.xy c t)‖
          ≤ ((15 / 8 : ℝ) * (1 + Real.log (Y : ℝ))) * ((3 * (Y : ℝ) ^ 2) * (t ^ 2)⁻¹) :=
            mul_le_mul hL hK2 (norm_nonneg _) (by positivity)
      _ = C_tail * (t ^ 2)⁻¹ := by dsimp [C_tail]; ring
  have hint_norm :
      ‖∫ t in (Set.Ioc (-T) T)ᶜ, f (Rectangle.xy c t)‖ ≤ C_tail * (2 / T) := by
    calc
      ‖∫ t in (Set.Ioc (-T) T)ᶜ, f (Rectangle.xy c t)‖
          ≤ ∫ t in (Set.Ioc (-T) T)ᶜ, C_tail * (t ^ 2)⁻¹ :=
            norm_integral_le_of_norm_le (hint_sq.const_mul C_tail) hpt
      _ = C_tail * ∫ t in (Set.Ioc (-T) T)ᶜ, (t ^ 2)⁻¹ := integral_const_mul _ _
      _ = C_tail * (2 / T) := by rw [hval_sq]
  have hdiv_le :
      ‖∫ t in (Set.Ioc (-T) T)ᶜ, f (Rectangle.xy c t)‖ / (2 * Real.pi) ≤
        C_tail * (2 / T) / (2 * Real.pi) :=
    div_le_div_of_nonneg_right hint_norm (by positivity)
  refine hdiv_le.trans ?_
  have hpi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have h1 : C_tail * (2 / T) / (2 * Real.pi) ≤ C_tail * (2 / T) / (2 * 2) :=
    div_le_div_of_nonneg_left (by dsimp [C_tail]; positivity) (by norm_num) (by linarith)
  refine h1.trans ?_
  dsimp [C_tail]
  have h2 : ((15 / 8 : ℝ) * (1 + Real.log (Y : ℝ))) * (3 * (Y : ℝ) ^ 2) * (2 / T) / (2 * 2) =
      (45 / 16 : ℝ) * ((Y : ℝ) ^ 2 * (1 + Real.log (Y : ℝ)) / T) := by
    field_simp [hT.ne']; ring
  rw [h2]
  have h3 : 6 * (Y : ℝ) ^ 2 * (1 + Real.log (Y : ℝ)) / T =
      6 * ((Y : ℝ) ^ 2 * (1 + Real.log (Y : ℝ)) / T) := by ring
  rw [h3]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

/-- Unified bound on the three shifted edges (`x = 1 - δ`, `y = -T`, `y = T`) of the Perron–Cesàro
rectangle `[1 - δ, 1 + 1 / log Y] × [-T, T]` (`Y ≥ 3`, `T ≥ 2`, `0 < δ ≤ 1 / 4`). -/
private lemma norm_cesaro_shifted_three_edges_le {Y : ℕ} (hY : 3 ≤ Y) {T δ B : ℝ}
    (hT : 2 ≤ T) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 4) (hB : 0 ≤ B)
    {G : ℂ → ℂ}
    (hG_left : ∀ t ∈ Set.Icc (-T) T, ‖G (Rectangle.xy (1 - δ) t)‖ ≤ B)
    (hG_bot : ∀ x ∈ Set.Icc (1 - δ) (1 + 1 / Real.log (Y : ℝ)), ‖G (Rectangle.xy x (-T))‖ ≤ B)
    (hG_top : ∀ x ∈ Set.Icc (1 - δ) (1 + 1 / Real.log (Y : ℝ)), ‖G (Rectangle.xy x T)‖ ≤ B) :
    let c : ℝ := 1 + 1 / Real.log (Y : ℝ)
    let f : ℂ → ℂ := fun z => G z * perronCesaroKernel (Y : ℝ) z
    ‖Rectangle.verticalEdge f (1 - δ) (-T) T‖ +
      ‖Rectangle.horizontalEdge f (-T) (1 - δ) c‖ +
      ‖Rectangle.horizontalEdge f T (1 - δ) c‖ ≤
      2 * (Y : ℝ) ^ 2 * B / T ^ 2 +
        (Y : ℝ) ^ 2 * B * Real.exp (-δ * Real.log (Y : ℝ)) := by
  intro c f
  have hY_pos : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.mpr (by omega)
  have hY_ge1 : (1 : ℝ) ≤ (Y : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hT_pos : 0 < T := by linarith
  have hlogY_gt1 : 1 < Real.log (Y : ℝ) := by
    have he : Real.exp 1 < (Y : ℝ) := lt_of_lt_of_le (Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < 3))
      (by exact_mod_cast hY : (3 : ℝ) ≤ (Y : ℝ))
    have hl := Real.log_lt_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at hl
  have hlogY_pos : 0 < Real.log (Y : ℝ) := lt_trans zero_lt_one hlogY_gt1
  have ha_lt_c : 1 - δ < c := by
    dsimp [c]; linarith [div_pos zero_lt_one hlogY_pos]
  have hYc : (Y : ℝ) ^ (c + 1) ≤ 3 * (Y : ℝ) ^ 2 := by
    rw [Real.rpow_def_of_pos hY_pos]
    have hexp_arg : Real.log (Y : ℝ) * (c + 1) = 1 + 2 * Real.log (Y : ℝ) := by
      dsimp [c]; field_simp [hlogY_pos.ne']; ring
    rw [hexp_arg, Real.exp_add,
      show (2 : ℝ) * Real.log (Y : ℝ) = ((2 : ℕ) : ℝ) * Real.log (Y : ℝ) by norm_num,
      Real.exp_nat_mul, Real.exp_log hY_pos]
    exact mul_le_mul_of_nonneg_right (Real.exp_one_lt_d9.le.trans (by norm_num)) (sq_nonneg _)
  -- 1. Left vertical edge `x = 1 - δ` (`‖·‖ ≤ Y^2 * B * exp(-δ * log Y)`).
  have hleft :
      ‖Rectangle.verticalEdge f (1 - δ) (-T) T‖ ≤
        (Y : ℝ) ^ 2 * B * Real.exp (-δ * Real.log (Y : ℝ)) := by
    unfold Rectangle.verticalEdge
    rw [norm_div, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
    set C_L : ℝ := 2 * (Y : ℝ) ^ 2 * B * Real.exp (-δ * Real.log (Y : ℝ))
    have hCL_nn : 0 ≤ C_L := by dsimp [C_L]; positivity
    have hY_left : (Y : ℝ) ^ ((1 - δ) + 1) = (Y : ℝ) ^ 2 * Real.exp (-δ * Real.log (Y : ℝ)) := by
      rw [Real.rpow_def_of_pos hY_pos]
      have harg : Real.log (Y : ℝ) * ((1 - δ) + 1) =
          ((2 : ℕ) : ℝ) * Real.log (Y : ℝ) + (-δ * Real.log (Y : ℝ)) := by push_cast; ring
      rw [harg, Real.exp_add, Real.exp_nat_mul, Real.exp_log hY_pos]
    have hpt : ∀ᵐ t : ℝ ∂volume.restrict (Set.Ioc (-T) T),
        ‖f (Rectangle.xy (1 - δ) t)‖ ≤ C_L * (1 + t ^ 2)⁻¹ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have htIcc : t ∈ Set.Icc (-T) T := ⟨ht.1.le, ht.2⟩
      dsimp [f]; rw [norm_mul]
      have hGt := hG_left t htIcc
      have hK := norm_perronCesaroKernel_xy_le hY_pos (by linarith : 0 < 1 - δ) (t := t)
      rw [hY_left] at hK
      have hden : (1 / 2 : ℝ) * (1 + t ^ 2) ≤ (1 - δ) ^ 2 + t ^ 2 := by nlinarith
      have hK2 : ‖perronCesaroKernel (Y : ℝ) (Rectangle.xy (1 - δ) t)‖ ≤
          2 * (Y : ℝ) ^ 2 * Real.exp (-δ * Real.log (Y : ℝ)) * (1 + t ^ 2)⁻¹ := by
        refine hK.trans ?_
        have h1 : (Y : ℝ) ^ 2 * Real.exp (-δ * Real.log (Y : ℝ)) / ((1 - δ) ^ 2 + t ^ 2) ≤
            (Y : ℝ) ^ 2 * Real.exp (-δ * Real.log (Y : ℝ)) / ((1 / 2 : ℝ) * (1 + t ^ 2)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        refine h1.trans_eq ?_
        have h1t : 1 + t ^ 2 ≠ 0 := by positivity
        field_simp [h1t]
      calc
        ‖G (Rectangle.xy (1 - δ) t)‖ * ‖perronCesaroKernel (Y : ℝ) (Rectangle.xy (1 - δ) t)‖
            ≤ B * (2 * (Y : ℝ) ^ 2 * Real.exp (-δ * Real.log (Y : ℝ)) * (1 + t ^ 2)⁻¹) :=
              mul_le_mul hGt hK2 (norm_nonneg _) hB
        _ = C_L * (1 + t ^ 2)⁻¹ := by dsimp [C_L]; ring
    have hint_L :
        ‖∫ t in Set.Ioc (-T) T, f (Rectangle.xy (1 - δ) t)‖ ≤ C_L * Real.pi := by
      calc
        ‖∫ t in Set.Ioc (-T) T, f (Rectangle.xy (1 - δ) t)‖
            ≤ ∫ t in Set.Ioc (-T) T, C_L * (1 + t ^ 2)⁻¹ :=
              norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul C_L).integrableOn hpt
        _ ≤ ∫ t : ℝ, C_L * (1 + t ^ 2)⁻¹ :=
              MeasureTheory.setIntegral_le_integral (integrable_inv_one_add_sq.const_mul C_L)
                (Eventually.of_forall fun t => by positivity)
        _ = C_L * ∫ t : ℝ, (1 + t ^ 2)⁻¹ := integral_const_mul _ _
        _ = C_L * Real.pi := by rw [integral_univ_inv_one_add_sq]
    have hdiv := div_le_div_of_nonneg_right hint_L (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    refine hdiv.trans_eq ?_
    dsimp [C_L]; field_simp [Real.pi_pos.ne']
  -- 2. Bottom & top horizontal edges `y = ±T` (`‖·‖ ≤ Y^2 * B / T^2` each).
  have hhoriz : ∀ y : ℝ, |y| = T →
      (∀ x ∈ Set.Icc (1 - δ) c, ‖G (Rectangle.xy x y)‖ ≤ B) →
      ‖Rectangle.horizontalEdge f y (1 - δ) c‖ ≤ (Y : ℝ) ^ 2 * B / T ^ 2 := by
    intro y hy hGy
    unfold Rectangle.horizontalEdge
    rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    have hint :
        ‖∫ x in (1 - δ)..c, f (Rectangle.xy x y)‖ ≤
          (B * (3 * (Y : ℝ) ^ 2 / T ^ 2)) * |c - (1 - δ)| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
      rw [Set.uIoc_of_le ha_lt_c.le] at hx
      have hxIcc : x ∈ Set.Icc (1 - δ) c := ⟨hx.1.le, hx.2⟩
      dsimp [f]; rw [norm_mul]
      have hGx := hGy x hxIcc
      unfold perronCesaroKernel
      rw [norm_div, norm_cpow_pos_real hY_pos, norm_mul]
      have hre : (Rectangle.xy x y + 1).re = x + 1 := by simp [Rectangle.xy]
      rw [hre]
      have hYx : (Y : ℝ) ^ (x + 1) ≤ 3 * (Y : ℝ) ^ 2 :=
        (Real.rpow_le_rpow_of_exponent_le hY_ge1 (by linarith [hx.2])).trans hYc
      have him1 : T ≤ ‖Rectangle.xy x y‖ := by
        have := Complex.abs_im_le_norm (Rectangle.xy x y); simpa [Rectangle.xy, hy] using this
      have him2 : T ≤ ‖Rectangle.xy x y + 1‖ := by
        have := Complex.abs_im_le_norm (Rectangle.xy x y + 1); simpa [Rectangle.xy, hy] using this
      have hden : T ^ 2 ≤ ‖Rectangle.xy x y‖ * ‖Rectangle.xy x y + 1‖ := by
        rw [sq]; exact mul_le_mul him1 him2 hT_pos.le (norm_nonneg _)
      have hK_le :
          (Y : ℝ) ^ (x + 1) / (‖Rectangle.xy x y‖ * ‖Rectangle.xy x y + 1‖) ≤ 3 * (Y : ℝ) ^ 2 / T ^ 2 :=
        div_le_div₀ (by positivity) hYx (pow_pos hT_pos 2) hden
      exact mul_le_mul hGx hK_le (by positivity) hB
    have hlen : |c - (1 - δ)| ≤ 5 / 4 := by
      rw [abs_of_pos (sub_pos.mpr ha_lt_c)]
      have hinv_le1 : 1 / Real.log (Y : ℝ) ≤ 1 := (div_le_one hlogY_pos).mpr hlogY_gt1.le
      dsimp [c]; linarith
    have hint2 :
        ‖∫ x in (1 - δ)..c, f (Rectangle.xy x y)‖ ≤ (B * (3 * (Y : ℝ) ^ 2 / T ^ 2)) * (5 / 4) :=
      hint.trans (mul_le_mul_of_nonneg_left hlen (by positivity))
    have hdiv := div_le_div_of_nonneg_right hint2 (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    refine hdiv.trans ?_
    have hpi2 : (4 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    have h1 : (B * (3 * (Y : ℝ) ^ 2 / T ^ 2)) * (5 / 4) / (2 * Real.pi) ≤
        (B * (3 * (Y : ℝ) ^ 2 / T ^ 2)) * (5 / 4) / 4 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hpi2
    refine h1.trans ?_
    have h2 : (B * (3 * (Y : ℝ) ^ 2 / T ^ 2)) * (5 / 4) / 4 =
        (15 / 16 : ℝ) * ((Y : ℝ) ^ 2 * B / T ^ 2) := by
      field_simp [hT_pos.ne']; ring
    rw [h2]
    linarith [show (0 : ℝ) ≤ (Y : ℝ) ^ 2 * B / T ^ 2 by positivity]
  have hbot := hhoriz (-T) (by rw [abs_neg, abs_of_pos hT_pos]) hG_bot
  have htop := hhoriz T (abs_of_pos hT_pos) hG_top
  have htwo : (Y : ℝ) ^ 2 * B / T ^ 2 + (Y : ℝ) ^ 2 * B / T ^ 2 = 2 * (Y : ℝ) ^ 2 * B / T ^ 2 := by ring
  linarith
/-- **Master Shifted-Rectangle Bound for `cesaroTwistedFullPsi Y χ` (`χ ≠ 1`)**:
shifts the vertical Perron–Cesàro integral of `cesaroTwistedFullPsi Y χ` from
`c = 1 + 1 / Real.log Y` to `1 - δ` at height `T` (`Y ≥ 3`, `T ≥ 2`, `0 < δ ≤ 1 / 4`). -/
theorem norm_cesaroTwistedFullPsi_le_of_strip_logDeriv {Y : ℕ} (hY : 3 ≤ Y)
    {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    {T δ B : ℝ} (hT : 2 ≤ T) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 4) (hB : 0 ≤ B)
    (hnz : ∀ z ∈ Rectangle.closedRect (1 - δ) (1 + 1 / Real.log (Y : ℝ)) (-T) T,
      DirichletCharacter.LFunction χ z ≠ 0)
    (hlogD : ∀ z ∈ Rectangle.closedRect (1 - δ) (1 + 1 / Real.log (Y : ℝ)) (-T) T,
      ‖deriv (DirichletCharacter.LFunction χ) z / DirichletCharacter.LFunction χ z‖ ≤ B) :
    ‖cesaroTwistedFullPsi Y χ‖ ≤
      6 * (Y : ℝ) ^ 2 * (1 + Real.log (Y : ℝ)) / T +
        2 * (Y : ℝ) ^ 2 * B / T ^ 2 +
        (Y : ℝ) ^ 2 * B * Real.exp (-δ * Real.log (Y : ℝ)) := by
  have hY1 : 1 ≤ Y := by omega
  have hY_pos : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.mpr hY1
  have hT_pos : 0 < T := by linarith
  have hlogY_gt1 : 1 < Real.log (Y : ℝ) := by
    have he : Real.exp 1 < (Y : ℝ) := lt_of_lt_of_le (Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < 3))
      (by exact_mod_cast hY : (3 : ℝ) ≤ (Y : ℝ))
    have hl := Real.log_lt_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at hl
  have hlogY_pos : 0 < Real.log (Y : ℝ) := lt_trans zero_lt_one hlogY_gt1
  set c : ℝ := 1 + 1 / Real.log (Y : ℝ)
  have hc_gt1 : 1 < c := by dsimp [c]; linarith [div_pos zero_lt_one hlogY_pos]
  have ha_lt_c : 1 - δ < c := by linarith
  let G : ℂ → ℂ := fun z =>
    -deriv (DirichletCharacter.LFunction χ) z / DirichletCharacter.LFunction χ z
  let f : ℂ → ℂ := fun z => G z * perronCesaroKernel (Y : ℝ) z
  have hces_eq : cesaroTwistedFullPsi Y χ = (∫ t : ℝ, f (Rectangle.xy c t)) / (2 * Real.pi) :=
    (cesaroTwistedFullPsi_eq_vertical_integral hY1 hc_gt1 χ).2
  -- Holomorphicity of `f` on `closedRect (1 - δ) c (-T) T`.
  have hL_entire : Differentiable ℂ (DirichletCharacter.LFunction χ) :=
    DirichletCharacter.differentiable_LFunction hχ
  have hdL_entire : Differentiable ℂ (deriv (DirichletCharacter.LFunction χ)) :=
    differentiableOn_univ.mp (hL_entire.differentiableOn.deriv isOpen_univ)
  have hf_diff : DifferentiableOn ℂ f (Rectangle.closedRect (1 - δ) c (-T) T) := by
    intro z hz
    obtain ⟨hx, _⟩ := Complex.mem_reProdIm.mp hz
    rw [Set.uIcc_of_le ha_lt_c.le] at hx
    have hz_re : 3 / 4 ≤ z.re := by linarith [hx.1]
    have hz0 : z ≠ 0 := by intro h; rw [h] at hz_re; simp at hz_re; linarith
    have hzm1 : z ≠ -1 := by intro h; rw [h] at hz_re; simp at hz_re; linarith
    have hG_at : DifferentiableAt ℂ G z :=
      ((hdL_entire z).neg).div (hL_entire z) (hnz z hz)
    exact (hG_at.mul (differentiableAt_perronCesaroKernel hY_pos hz0 hzm1)).differentiableWithinAt
  have hrect0 := Rectangle.boundaryIntegral_zero hf_diff
  unfold Rectangle.boundaryIntegral at hrect0
  have hve_eq : Rectangle.verticalEdge f c (-T) T =
      Rectangle.verticalEdge f (1 - δ) (-T) T -
        Rectangle.horizontalEdge f (-T) (1 - δ) c +
        Rectangle.horizontalEdge f T (1 - δ) c := by
    linear_combination hrect0
  have hmem_rect : ∀ x ∈ Set.Icc (1 - δ) c, ∀ t ∈ Set.Icc (-T) T,
      Rectangle.xy x t ∈ Rectangle.closedRect (1 - δ) c (-T) T := by
    intro x hx t ht
    refine Complex.mem_reProdIm.mpr ⟨?_, ?_⟩
    · rw [Rectangle.xy_re, Set.uIcc_of_le ha_lt_c.le]; exact hx
    · rw [Rectangle.xy_im, Set.uIcc_of_le (by linarith : -T ≤ T)]; exact ht
  have hG_norm : ∀ z ∈ Rectangle.closedRect (1 - δ) c (-T) T, ‖G z‖ ≤ B := by
    intro z hz; dsimp [G]; rw [neg_div, norm_neg]; exact hlogD z hz
  have htail := norm_cesaro_vertical_tail_le hY hT_pos χ
  have h3edges := norm_cesaro_shifted_three_edges_le hY hT hδ_pos hδ_le hB (G := G)
    (fun t ht => hG_norm _ (hmem_rect (1 - δ) ⟨le_rfl, ha_lt_c.le⟩ t ht))
    (fun x hx => hG_norm _ (hmem_rect x hx (-T) ⟨le_rfl, by linarith⟩))
    (fun x hx => hG_norm _ (hmem_rect x hx T ⟨by linarith, le_rfl⟩))
  rw [hces_eq]
  have hsplit : (∫ t : ℝ, f (Rectangle.xy c t)) / (2 * Real.pi) =
      ((∫ t : ℝ, f (Rectangle.xy c t)) / (2 * Real.pi) - Rectangle.verticalEdge f c (-T) T) +
        Rectangle.verticalEdge f c (-T) T := by ring
  rw [hsplit]
  have htri1 := norm_add_le
    ((∫ t : ℝ, f (Rectangle.xy c t)) / (2 * Real.pi) - Rectangle.verticalEdge f c (-T) T)
    (Rectangle.verticalEdge f c (-T) T)
  have htri2 : ‖Rectangle.verticalEdge f c (-T) T‖ ≤
      ‖Rectangle.verticalEdge f (1 - δ) (-T) T‖ +
        ‖Rectangle.horizontalEdge f (-T) (1 - δ) c‖ +
        ‖Rectangle.horizontalEdge f T (1 - δ) c‖ := by
    rw [hve_eq]
    calc
      _ ≤ ‖Rectangle.verticalEdge f (1 - δ) (-T) T - Rectangle.horizontalEdge f (-T) (1 - δ) c‖ +
            ‖Rectangle.horizontalEdge f T (1 - δ) c‖ := norm_add_le _ _
      _ ≤ _ := add_le_add (norm_sub_le _ _) le_rfl
  linarith

/-- **Master Shifted-Rectangle Bound for `cesaroFullPsi Y` (`q = 1`, `riemannZeta`)**:
shifts the vertical Perron–Cesàro integral of `cesaroFullPsi Y` across the simple pole at `s = 1`
(extracting the exact residue `Y^2 / 2` via `Rectangle.residues`) to `1 - δ` at height `T`. -/
theorem abs_cesaroFullPsi_sub_half_sq_le_of_strip_logDeriv {Y : ℕ} (hY : 3 ≤ Y)
    {T δ B : ℝ} (hT : 2 ≤ T) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 4) (hB : 0 ≤ B)
    (hnz : ∀ z ∈ Rectangle.closedRect (1 - δ) (1 + 1 / Real.log (Y : ℝ)) (-T) T,
      z ≠ 1 → riemannZeta z ≠ 0)
    (hG_left : ∀ t ∈ Set.Icc (-T) T,
      ‖-deriv riemannZeta (Rectangle.xy (1 - δ) t) / riemannZeta (Rectangle.xy (1 - δ) t)‖ ≤ B)
    (hG_bot : ∀ x ∈ Set.Icc (1 - δ) (1 + 1 / Real.log (Y : ℝ)),
      ‖-deriv riemannZeta (Rectangle.xy x (-T)) / riemannZeta (Rectangle.xy x (-T))‖ ≤ B)
    (hG_top : ∀ x ∈ Set.Icc (1 - δ) (1 + 1 / Real.log (Y : ℝ)),
      ‖-deriv riemannZeta (Rectangle.xy x T) / riemannZeta (Rectangle.xy x T)‖ ≤ B) :
    |cesaroFullPsi Y - (Y : ℝ) ^ 2 / 2| ≤
      6 * (Y : ℝ) ^ 2 * (1 + Real.log (Y : ℝ)) / T +
        2 * (Y : ℝ) ^ 2 * B / T ^ 2 +
        (Y : ℝ) ^ 2 * B * Real.exp (-δ * Real.log (Y : ℝ)) := by
  have hY1 : 1 ≤ Y := by omega
  have hY_pos : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.mpr hY1
  have hT_pos : 0 < T := by linarith
  have hlogY_gt1 : 1 < Real.log (Y : ℝ) := by
    have he : Real.exp 1 < (Y : ℝ) := lt_of_lt_of_le (Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < 3))
      (by exact_mod_cast hY : (3 : ℝ) ≤ (Y : ℝ))
    have hl := Real.log_lt_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at hl
  have hlogY_pos : 0 < Real.log (Y : ℝ) := lt_trans zero_lt_one hlogY_gt1
  set c : ℝ := 1 + 1 / Real.log (Y : ℝ)
  have hc_gt1 : 1 < c := by dsimp [c]; linarith [div_pos zero_lt_one hlogY_pos]
  have ha_lt_c : 1 - δ < c := by linarith
  let G : ℂ → ℂ := fun z => -deriv riemannZeta z / riemannZeta z
  let f : ℂ → ℂ := fun z => G z * perronCesaroKernel (Y : ℝ) z
  have hces_eq : ((cesaroFullPsi Y : ℝ) : ℂ) = (∫ t : ℝ, f (Rectangle.xy c t)) / (2 * Real.pi) :=
    (cesaroFullPsi_eq_vertical_integral hY1 hc_gt1).2
  -- Apply `Rectangle.residues` on `poles = {1}` with residue `(Y : ℂ)^2 / 2`.
  have h1_in : ∀ p ∈ ({(1 : ℂ)} : Finset ℂ), p ∈ Rectangle.innerRect (1 - δ) c (-T) T := by
    intro p hp; rw [Finset.mem_singleton.mp hp]
    exact Complex.mem_reProdIm.mpr ⟨⟨by simp; linarith, by simp; exact hc_gt1⟩,
      ⟨by simp; linarith, by simp; linarith⟩⟩
  have hopen_c1 : IsOpen ({(1 : ℂ)}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hzeta_on : DifferentiableOn ℂ riemannZeta ({(1 : ℂ)}ᶜ) :=
    fun w (hw : w ≠ 1) => (differentiableAt_riemannZeta hw).differentiableWithinAt
  have hf_diff :
      DifferentiableOn ℂ f (Rectangle.closedRect (1 - δ) c (-T) T \ ↑({(1 : ℂ)} : Finset ℂ)) := by
    intro z hz
    have hz1 : z ≠ 1 := fun h => hz.2 (by simp [h])
    obtain ⟨hx, _⟩ := Complex.mem_reProdIm.mp hz.1
    rw [Set.uIcc_of_le ha_lt_c.le] at hx
    have hz_re : 3 / 4 ≤ z.re := by linarith [hx.1]
    have hz0 : z ≠ 0 := by intro h; rw [h] at hz_re; simp at hz_re; linarith
    have hzm1 : z ≠ -1 := by intro h; rw [h] at hz_re; simp at hz_re; linarith
    have hd_zeta : DifferentiableAt ℂ (deriv riemannZeta) z :=
      (hzeta_on.deriv hopen_c1).differentiableAt (hopen_c1.mem_nhds hz1)
    have hG_at : DifferentiableAt ℂ G z :=
      (hd_zeta.neg).div (differentiableAt_riemannZeta hz1) (hnz z hz.1 hz1)
    exact (hG_at.mul (differentiableAt_perronCesaroKernel hY_pos hz0 hzm1)).differentiableWithinAt
  have hres_lim : ∀ p ∈ ({(1 : ℂ)} : Finset ℂ),
      Tendsto (fun z => f z * (z - p)) (𝓝[≠] p) (𝓝 (((Y : ℝ) ^ 2 / 2 : ℝ) : ℂ)) := by
    intro p hp; rw [Finset.mem_singleton.mp hp]
    have hlim1 : Tendsto (fun z : ℂ => G z * (z - 1)) (𝓝[≠] (1 : ℂ)) (𝓝 (1 : ℂ)) := by
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      refine ⟨min (1 / 12) (ε / 43), lt_min (by norm_num) (by positivity), fun z hz_ne hz_dist => ?_⟩
      have hz1 : z ≠ 1 := hz_ne
      have hz_lt12 : dist z 1 < 1 / 12 := lt_of_lt_of_le hz_dist (min_le_left _ _)
      have hz_ltε : dist z 1 < ε / 43 := lt_of_lt_of_le hz_dist (min_le_right _ _)
      have hz_ball : z ∈ closedBall (1 : ℂ) (1 / 12) := mem_closedBall.mpr hz_lt12.le
      have h42 := norm_neg_logDeriv_riemannZeta_sub_pole_le_near_one hz_ball hz1
      rw [dist_eq_norm] at hz_ltε ⊢
      have hid : G z * (z - 1) - 1 = (G z - (z - 1)⁻¹) * (z - 1) := by
        have hsub : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
        dsimp [G]; field_simp [hsub]
      rw [hid, norm_mul]
      calc
        ‖G z - (z - 1)⁻¹‖ * ‖z - 1‖ ≤ 42 * (ε / 43) :=
          mul_le_mul h42 hz_ltε.le (norm_nonneg _) (by norm_num)
        _ < ε := by linarith
    have hcontK : ContinuousAt (perronCesaroKernel (Y : ℝ)) 1 :=
      (differentiableAt_perronCesaroKernel hY_pos one_ne_zero (by norm_num)).continuousAt
    have hvalK : perronCesaroKernel (Y : ℝ) 1 = (((Y : ℝ) ^ 2 / 2 : ℝ) : ℂ) := by
      unfold perronCesaroKernel
      have h11 : ((1 : ℂ) + 1) = ((2 : ℕ) : ℂ) := by norm_num
      rw [h11, Complex.cpow_natCast]; push_cast; ring
    have hlimK : Tendsto (perronCesaroKernel (Y : ℝ)) (𝓝[≠] (1 : ℂ))
        (𝓝 (((Y : ℝ) ^ 2 / 2 : ℝ) : ℂ)) := by
      have htK := hcontK.tendsto
      rw [hvalK] at htK
      exact tendsto_nhdsWithin_of_tendsto_nhds htK
    have hprod := hlim1.mul hlimK
    rw [one_mul] at hprod
    refine hprod.congr' (Eventually.of_forall fun z => ?_)
    dsimp [f]; ring
  have hrect := Rectangle.residues h1_in hf_diff hres_lim
  rw [Finset.sum_singleton] at hrect
  unfold Rectangle.boundaryIntegral at hrect
  have hve_diff :
      Rectangle.verticalEdge f c (-T) T - (((Y : ℝ) ^ 2 / 2 : ℝ) : ℂ) =
        Rectangle.verticalEdge f (1 - δ) (-T) T -
          Rectangle.horizontalEdge f (-T) (1 - δ) c +
          Rectangle.horizontalEdge f T (1 - δ) c := by
    linear_combination hrect
  have htail := norm_cesaro_vertical_tail_le hY hT_pos (1 : DirichletCharacter ℂ 1)
  rw [DirichletCharacter.LFunction_modOne_eq] at htail
  have h3edges := norm_cesaro_shifted_three_edges_le hY hT hδ_pos hδ_le hB (G := G)
    hG_left hG_bot hG_top
  have hnorm_eq :
      |cesaroFullPsi Y - (Y : ℝ) ^ 2 / 2| =
        ‖((cesaroFullPsi Y : ℝ) : ℂ) - (((Y : ℝ) ^ 2 / 2 : ℝ) : ℂ)‖ := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_eq, hces_eq]
  have hsplit :
      (∫ t : ℝ, f (Rectangle.xy c t)) / (2 * Real.pi) - (((Y : ℝ) ^ 2 / 2 : ℝ) : ℂ) =
        ((∫ t : ℝ, f (Rectangle.xy c t)) / (2 * Real.pi) - Rectangle.verticalEdge f c (-T) T) +
          (Rectangle.verticalEdge f c (-T) T - (((Y : ℝ) ^ 2 / 2 : ℝ) : ℂ)) := by ring
  rw [hsplit]
  have htri1 := norm_add_le
    ((∫ t : ℝ, f (Rectangle.xy c t)) / (2 * Real.pi) - Rectangle.verticalEdge f c (-T) T)
    (Rectangle.verticalEdge f c (-T) T - (((Y : ℝ) ^ 2 / 2 : ℝ) : ℂ))
  have htri2 :
      ‖Rectangle.verticalEdge f c (-T) T - (((Y : ℝ) ^ 2 / 2 : ℝ) : ℂ)‖ ≤
        ‖Rectangle.verticalEdge f (1 - δ) (-T) T‖ +
          ‖Rectangle.horizontalEdge f (-T) (1 - δ) c‖ +
          ‖Rectangle.horizontalEdge f T (1 - δ) c‖ := by
    rw [hve_diff]
    calc
      _ ≤ ‖Rectangle.verticalEdge f (1 - δ) (-T) T - Rectangle.horizontalEdge f (-T) (1 - δ) c‖ +
            ‖Rectangle.horizontalEdge f T (1 - δ) c‖ := norm_add_le _ _
      _ ≤ _ := add_le_add (norm_sub_le _ _) le_rfl
  linarith

end TruthMines.GoldbachConjecture

end
