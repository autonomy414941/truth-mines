module

public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import TruthMines.Results.BlochAndLandauConstants.BonkDistortion

/-!
# Normal-Family-Free Hyperbolic Reduction, Schlicht-Disk Criterion, and Ahlfors's Bound

Establishes the analytic bridge from arbitrary holomorphic functions `F` on `ball (0 : ℂ) 1` with
`deriv F 0 = 1` to normalized Bloch functions `G` with `G 0 = 0` and
`IsNormalizedBlochDeriv (deriv G)`:

1. `le_blochConstant_of_normalized`: normal-family-free reduction via radial rescaling `s ∈ (0, 1)`
   and interior maximization of `(1 - ‖z‖^2)‖F_s'(z)‖` on `closedBall 0 1`, avoiding Montel's
   theorem completely.
2. `schlicht_disk_of_pos_re_deriv`: Noshiro–Warschawski univalence on `ball 0 r` (`0 < r < 1`)
   combined with open-mapping connectedness and radial integral boundary projection to produce a
   shifted schlicht disk `ball c ρ` inside `G '' ball 0 r`.
3. `ahlfors_bloch_lower_bound` and `ahlfors_landau_lower_bound`: unconditional proof of Ahlfors's
   classical theorem $\frac{\sqrt{3}}{4} \le \mathcal{B} \le \mathcal{L}$ by integrating Bonk's
   sharp distortion inequality.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.BlochAndLandauConstants

open Metric Set Filter

/-- Möbius disk automorphism $\psi_b(w) = \frac{w + b}{1 + \bar{b} w}$ sending $0 \mapsto b$. -/
noncomputable def diskAut (b w : ℂ) : ℂ :=
  (w + b) / (1 + star b * w)

lemma diskAut_denom_ne_zero {b w : ℂ} (hb : ‖b‖ < 1) (hw : ‖w‖ ≤ 1) :
    1 + star b * w ≠ 0 := by
  intro hzero
  have h1 : ‖star b * w‖ < 1 := by
    rw [norm_mul, norm_star]
    calc ‖b‖ * ‖w‖ ≤ ‖b‖ * 1 := mul_le_mul_of_nonneg_left hw (norm_nonneg b)
      _ = ‖b‖ := mul_one _
      _ < 1 := hb
  have h2 : ‖star b * w‖ = 1 := by
    have hbw : star b * w = -1 := eq_neg_of_add_eq_zero_right hzero
    rw [hbw, norm_neg, norm_one]
  linarith

lemma diskAut_norm_sq_sub {b w : ℂ} :
    ‖1 + star b * w‖ ^ 2 - ‖w + b‖ ^ 2 = (1 - ‖b‖ ^ 2) * (1 - ‖w‖ ^ 2) := by
  simp only [complex_norm_sq_eq, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
    Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

lemma diskAut_mem_ball {b w : ℂ} (hb : ‖b‖ < 1) (hw : w ∈ ball (0 : ℂ) 1) :
    diskAut b w ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball, dist_zero_right] at hw ⊢
  have hden_pos : 0 < ‖1 + star b * w‖ := norm_pos_iff.mpr (diskAut_denom_ne_zero hb hw.le)
  unfold diskAut
  rw [norm_div, div_lt_one hden_pos]
  have hpos : 0 < ‖1 + star b * w‖ ^ 2 - ‖w + b‖ ^ 2 := by
    rw [diskAut_norm_sq_sub]
    have hb2 : 0 < 1 - ‖b‖ ^ 2 := by nlinarith [norm_nonneg b]
    have hw2 : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    positivity
  nlinarith [norm_nonneg (w + b)]

lemma one_sub_norm_diskAut_sq {b w : ℂ} (hb : ‖b‖ < 1) (hw : ‖w‖ ≤ 1) :
    1 - ‖diskAut b w‖ ^ 2 = (1 - ‖b‖ ^ 2) * (1 - ‖w‖ ^ 2) / ‖1 + star b * w‖ ^ 2 := by
  have hden_ne : ‖1 + star b * w‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (diskAut_denom_ne_zero hb hw))
  unfold diskAut
  rw [norm_div, div_pow, one_sub_div hden_ne, diskAut_norm_sq_sub]

lemma diskAut_hasDerivAt {b w : ℂ} (hb : ‖b‖ < 1) (hw : ‖w‖ ≤ 1) :
    HasDerivAt (diskAut b) (((1 - ‖b‖ ^ 2 : ℝ) : ℂ) / (1 + star b * w) ^ 2) w := by
  have hnum : HasDerivAt (fun z : ℂ => z + b) 1 w := (hasDerivAt_id w).add_const b
  have hden : HasDerivAt (fun z : ℂ => 1 + star b * z) (star b) w := by
    simpa using ((hasDerivAt_id w).const_mul (star b)).const_add 1
  have hden_ne : 1 + star b * w ≠ 0 := diskAut_denom_ne_zero hb hw
  have hq := hnum.div hden hden_ne
  unfold diskAut
  convert hq using 1
  have hnorm_b : ((‖b‖ ^ 2 : ℝ) : ℂ) = star b * b := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm]
    rfl
  rw [Complex.ofReal_sub, Complex.ofReal_one, hnorm_b]
  congr 1
  ring

lemma diskAut_differentiableAt {b w : ℂ} (hb : ‖b‖ < 1) (hw : ‖w‖ ≤ 1) :
    DifferentiableAt ℂ (diskAut b) w :=
  (diskAut_hasDerivAt hb hw).differentiableAt

lemma diskAut_inv_left {b w : ℂ} (hb : ‖b‖ < 1) (hw : w ∈ ball (0 : ℂ) 1) :
    diskAut (-b) (diskAut b w) = w := by
  rw [mem_ball, dist_zero_right] at hw
  have hden1 : 1 + star b * w ≠ 0 := diskAut_denom_ne_zero hb hw.le
  have h1mb2 : (1 : ℂ) - star b * b ≠ 0 := by
    have hnorm_b : ((‖b‖ ^ 2 : ℝ) : ℂ) = star b * b := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm]
      rfl
    rw [← hnorm_b]
    have hpos : (1 : ℝ) - ‖b‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg b]
    exact_mod_cast hpos
  unfold diskAut
  rw [star_neg]
  have hden2 : 1 + -star b * ((w + b) / (1 + star b * w)) =
      (1 - star b * b) / (1 + star b * w) := by
    rw [mul_div_assoc', one_add_div hden1]
    congr 1
    ring
  have hnum2 : (w + b) / (1 + star b * w) + -b =
      (w * (1 - star b * b)) / (1 + star b * w) := by
    rw [← sub_eq_add_neg, div_sub' hden1]
    congr 1
    ring
  rw [hden2, hnum2, div_div_div_cancel_right₀ hden1, mul_div_cancel_right₀ w h1mb2]

lemma diskAut_inv_right {b z : ℂ} (hb : ‖b‖ < 1) (hz : z ∈ ball (0 : ℂ) 1) :
    diskAut b (diskAut (-b) z) = z := by
  have hnb : ‖-b‖ < 1 := by simpa using hb
  simpa using diskAut_inv_left hnb hz

/-- Normal-family-free reduction of `blochConstant` to normalized functions `G` on `ball 0 1`
with `G 0 = 0` and `IsNormalizedBlochDeriv (deriv G)`. -/
theorem le_blochConstant_of_normalized {B : ℝ} (hB : 0 < B)
    (h : ∀ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 1) → G 0 = 0 →
      IsNormalizedBlochDeriv (deriv G) →
      ∃ S, IsOpen S ∧ S ⊆ ball 0 1 ∧ ∃ x, G '' S = ball x B ∧ InjOn G S) :
    B ≤ blochConstant := by
  suffices hs_all : ∀ s ∈ Ioo (0 : ℝ) 1, s * B ≤ blochConstant by
    by_contra hlt
    push Not at hlt
    have hB_nonneg : 0 ≤ blochConstant := blochConstant_nonneg
    let s : ℝ := max (1 / 2) ((blochConstant + B) / (2 * B))
    have hs_gt : 0 < s := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hs_lt : s < 1 := by
      refine max_lt (by norm_num) ?_
      rw [div_lt_one (by positivity)]
      linarith
    have hs_le : s * B ≤ blochConstant := hs_all s ⟨hs_gt, hs_lt⟩
    have hs_ge : (blochConstant + B) / 2 ≤ s * B := by
      have h1 : (blochConstant + B) / (2 * B) ≤ s := le_max_right _ _
      calc (blochConstant + B) / 2
          = ((blochConstant + B) / (2 * B)) * B := by field_simp [hB.ne']
        _ ≤ s * B := mul_le_mul_of_nonneg_right h1 hB.le
    linarith
  intro s ⟨hs0, hs1⟩
  refine le_csSup blochSet_bddAbove ?_
  intro F hF hdF
  let Fs : ℂ → ℂ := fun z => ((s⁻¹ : ℝ) : ℂ) * F ((s : ℂ) * z)
  have hsC_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0.ne'
  have hFs_hasDeriv : ∀ {z : ℂ}, z ∈ ball (0 : ℂ) (1 / s) →
      HasDerivAt Fs (deriv F ((s : ℂ) * z)) z := by
    intro z hz
    rw [mem_ball, dist_zero_right] at hz
    have hsz : (s : ℂ) * z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le]
      exact (lt_div_iff₀' hs0).mp hz
    have hF_at : HasDerivAt F (deriv F ((s : ℂ) * z)) ((s : ℂ) * z) :=
      (hF.differentiableAt (isOpen_ball.mem_nhds hsz)).hasDerivAt
    have hlin : HasDerivAt (fun w : ℂ => (s : ℂ) * w) (s : ℂ) z := by
      simpa using (hasDerivAt_id z).const_mul (s : ℂ)
    have hc := (hF_at.comp z hlin).const_mul ((s⁻¹ : ℝ) : ℂ)
    change HasDerivAt Fs (((s⁻¹ : ℝ) : ℂ) * (deriv F ((s : ℂ) * z) * (s : ℂ))) z at hc
    have heq : ((s⁻¹ : ℝ) : ℂ) * (deriv F ((s : ℂ) * z) * (s : ℂ)) = deriv F ((s : ℂ) * z) := by
      push_cast
      field_simp [hsC_ne]
    rwa [heq] at hc
  have hFs_diff : DifferentiableOn ℂ Fs (ball 0 (1 / s)) :=
    fun _ hz => (hFs_hasDeriv hz).differentiableAt.differentiableWithinAt
  have hFs_deriv_eq : ∀ {z : ℂ}, z ∈ ball (0 : ℂ) (1 / s) → deriv Fs z = deriv F ((s : ℂ) * z) :=
    fun hz => (hFs_hasDeriv hz).deriv
  have h1_lt_invs : (1 : ℝ) < 1 / s := (one_lt_div hs0).mpr hs1
  have hcl_sub : closedBall (0 : ℂ) 1 ⊆ ball (0 : ℂ) (1 / s) :=
    closedBall_subset_ball h1_lt_invs
  have hdFs_cont : ContinuousOn (deriv Fs) (closedBall 0 1) :=
    ((hFs_diff.analyticOnNhd isOpen_ball).deriv.continuousOn).mono hcl_sub
  let Φ : ℂ → ℝ := fun z => (1 - ‖z‖ ^ 2) * ‖deriv Fs z‖
  have hΦ_cont : ContinuousOn Φ (closedBall 0 1) :=
    (continuousOn_const.sub (continuous_norm.continuousOn.pow 2)).mul hdFs_cont.norm
  rcases (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn
      ⟨0, mem_closedBall_self zero_le_one⟩ hΦ_cont with ⟨b, hb_cl, hb_max⟩
  rw [isMaxOn_iff] at hb_max
  have hΦ0 : Φ 0 = 1 := by
    have h0mem : (0 : ℂ) ∈ ball (0 : ℂ) (1 / s) := mem_ball_self (by positivity)
    simp [Φ, hFs_deriv_eq h0mem, hdF]
  set M : ℝ := Φ b
  have hM_ge_one : 1 ≤ M := by
    rw [← hΦ0]
    exact hb_max 0 (mem_closedBall_self zero_le_one)
  have hb_lt_one : ‖b‖ < 1 := by
    rw [mem_closedBall_zero_iff] at hb_cl
    refine lt_of_le_of_ne hb_cl ?_
    intro hnorm1
    have : M = 0 := by simp [M, Φ, hnorm1]
    linarith
  have hdFs_b_ne : deriv Fs b ≠ 0 := by
    intro hzero
    have : M = 0 := by simp [M, Φ, hzero]
    linarith
  let A : ℂ := ((1 - ‖b‖ ^ 2 : ℝ) : ℂ) * deriv Fs b
  have h1mb2_pos : 0 < 1 - ‖b‖ ^ 2 := by nlinarith [norm_nonneg b]
  have hA_norm : ‖A‖ = M := by
    dsimp [A, M, Φ]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1mb2_pos.le]
  have hA_ne : A ≠ 0 := by
    rw [← norm_ne_zero_iff, hA_norm]
    linarith
  let G : ℂ → ℂ := fun w => (Fs (diskAut b w) - Fs b) / A
  have hG0 : G 0 = 0 := by simp [G, diskAut]
  have hG_hasDeriv : ∀ {w : ℂ}, w ∈ ball (0 : ℂ) 1 →
      HasDerivAt G (deriv Fs (diskAut b w) / (deriv Fs b * (1 + star b * w) ^ 2)) w := by
    intro w hw
    have hw_le : ‖w‖ ≤ 1 := by
      rw [mem_ball, dist_zero_right] at hw
      exact hw.le
    have hbw_mem : diskAut b w ∈ ball (0 : ℂ) (1 / s) :=
      hcl_sub (ball_subset_closedBall (diskAut_mem_ball hb_lt_one hw))
    have hFs_w : HasDerivAt Fs (deriv Fs (diskAut b w)) (diskAut b w) := by
      rw [hFs_deriv_eq hbw_mem]
      exact hFs_hasDeriv hbw_mem
    have hcomp := ((hFs_w.comp w (diskAut_hasDerivAt hb_lt_one hw_le)).sub_const (Fs b)).div_const A
    change HasDerivAt G ((deriv Fs (diskAut b w) *
      (((1 - ‖b‖ ^ 2 : ℝ) : ℂ) / (1 + star b * w) ^ 2)) / A) w at hcomp
    have h1mbC : ((1 - ‖b‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1mb2_pos.ne'
    have hdenw : 1 + star b * w ≠ 0 := diskAut_denom_ne_zero hb_lt_one hw_le
    have heq : (deriv Fs (diskAut b w) * (((1 - ‖b‖ ^ 2 : ℝ) : ℂ) / (1 + star b * w) ^ 2)) / A =
        deriv Fs (diskAut b w) / (deriv Fs b * (1 + star b * w) ^ 2) := by
      dsimp [A]
      field_simp [h1mbC, hdFs_b_ne, hdenw]
    rwa [heq] at hcomp
  have hG_diff : DifferentiableOn ℂ G (ball 0 1) :=
    fun _ hw => (hG_hasDeriv hw).differentiableAt.differentiableWithinAt
  have hG_norm_bloch : IsNormalizedBlochDeriv (deriv G) := by
    refine ⟨(hG_diff.analyticOnNhd isOpen_ball).deriv.differentiableOn, ?_, ?_⟩
    · rw [(hG_hasDeriv (mem_ball_self zero_lt_one)).deriv]
      simp [diskAut, div_self hdFs_b_ne]
    · intro w hw
      rw [(hG_hasDeriv hw).deriv]
      have hw_le : ‖w‖ ≤ 1 := by
        rw [mem_ball, dist_zero_right] at hw
        exact hw.le
      have hbw_cl : diskAut b w ∈ closedBall (0 : ℂ) 1 :=
        ball_subset_closedBall (diskAut_mem_ball hb_lt_one hw)
      have hden_pos : 0 < ‖1 + star b * w‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr (diskAut_denom_ne_zero hb_lt_one hw_le))
      have hid := one_sub_norm_diskAut_sq hb_lt_one hw_le
      have hM_pos : 0 < M := by linarith
      calc (1 - ‖w‖ ^ 2) * ‖deriv Fs (diskAut b w) / (deriv Fs b * (1 + star b * w) ^ 2)‖
          = (1 - ‖w‖ ^ 2) * (‖deriv Fs (diskAut b w)‖ /
              (‖deriv Fs b‖ * ‖1 + star b * w‖ ^ 2)) := by
              rw [norm_div, norm_mul, norm_pow]
        _ = (((1 - ‖b‖ ^ 2) * (1 - ‖w‖ ^ 2) / ‖1 + star b * w‖ ^ 2) *
              ‖deriv Fs (diskAut b w)‖) / ((1 - ‖b‖ ^ 2) * ‖deriv Fs b‖) := by
              field_simp [h1mb2_pos.ne', norm_ne_zero_iff.mpr hdFs_b_ne, hden_pos.ne']
        _ = Φ (diskAut b w) / M := by
              rw [← hid]
        _ ≤ M / M := div_le_div_of_nonneg_right (hb_max _ hbw_cl) hM_pos.le
        _ = 1 := div_self hM_pos.ne'
  rcases h G hG_diff hG0 hG_norm_bloch with ⟨S, hS_open, hS_sub, c, hGS_eq, hG_inj⟩
  let Ψ : ℂ → ℂ := fun z => diskAut (-b) (((s⁻¹ : ℝ) : ℂ) * z)
  let Ξ : ℂ → ℂ := fun w => (s : ℂ) * diskAut b w
  let x₀ : ℂ := (s : ℂ) * (Fs b + A * c)
  let U : Set ℂ := {z : ℂ | (z ∈ ball (0 : ℂ) s ∧ Ψ z ∈ S) ∧ F z ∈ ball x₀ (s * B)}
  have hΨ_mem_ball : ∀ {z : ℂ}, z ∈ ball (0 : ℂ) s → ((s⁻¹ : ℝ) : ℂ) * z ∈ ball (0 : ℂ) 1 := by
    intro z hz
    rw [mem_ball, dist_zero_right] at hz ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hs0.le)]
    exact (inv_mul_lt_iff₀ hs0).mpr (by simpa using hz)
  have hΨ_contAt : ∀ {z : ℂ}, z ∈ ball (0 : ℂ) s → ContinuousAt Ψ z := by
    intro z hz
    have hnb : ‖-b‖ < 1 := by simpa using hb_lt_one
    have hmem := hΨ_mem_ball hz
    rw [mem_ball, dist_zero_right] at hmem
    have hd_aut : DifferentiableAt ℂ (diskAut (-b)) (((s⁻¹ : ℝ) : ℂ) * z) :=
      diskAut_differentiableAt hnb hmem.le
    exact hd_aut.continuousAt.comp (continuousAt_const.mul continuousAt_id)
  have hballs_sub : ball (0 : ℂ) s ⊆ ball (0 : ℂ) 1 := ball_subset_ball hs1.le
  have hU_sub : U ⊆ ball (0 : ℂ) 1 := fun _ hz => hballs_sub hz.1.1
  have hU_open : IsOpen U := by
    rw [Metric.isOpen_iff]
    intro z ⟨⟨hz_s, hz_S⟩, hz_F⟩
    have h1 : ∀ᶠ y in nhds z, y ∈ ball (0 : ℂ) s := isOpen_ball.mem_nhds hz_s
    have h2 : ∀ᶠ y in nhds z, Ψ y ∈ S := (hΨ_contAt hz_s).eventually (hS_open.mem_nhds hz_S)
    have hF_contAt : ContinuousAt F z :=
      (hF.differentiableAt (isOpen_ball.mem_nhds (hballs_sub hz_s))).continuousAt
    have h3 : ∀ᶠ y in nhds z, F y ∈ ball x₀ (s * B) :=
      hF_contAt.eventually (isOpen_ball.mem_nhds hz_F)
    exact Metric.eventually_nhds_iff.mp ((h1.and h2).and h3)
  have hΞ_mem_s : ∀ {w : ℂ}, w ∈ ball (0 : ℂ) 1 → Ξ w ∈ ball (0 : ℂ) s := by
    intro w hw
    have hbw := diskAut_mem_ball hb_lt_one hw
    rw [mem_ball, dist_zero_right] at hbw ⊢
    dsimp [Ξ]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le]
    nlinarith [norm_nonneg (diskAut b w)]
  have hΞΨ : ∀ {z : ℂ}, z ∈ ball (0 : ℂ) s → Ξ (Ψ z) = z := by
    intro z hz
    dsimp [Ξ, Ψ]
    rw [diskAut_inv_right hb_lt_one (hΨ_mem_ball hz)]
    push_cast
    field_simp [hsC_ne]
  have hΨΞ : ∀ {w : ℂ}, w ∈ ball (0 : ℂ) 1 → Ψ (Ξ w) = w := by
    intro w hw
    dsimp [Ψ, Ξ]
    have hmul : ((s⁻¹ : ℝ) : ℂ) * ((s : ℂ) * diskAut b w) = diskAut b w := by
      push_cast
      field_simp [hsC_ne]
    rw [hmul, diskAut_inv_left hb_lt_one hw]
  have hFΞ : ∀ {w : ℂ}, w ∈ ball (0 : ℂ) 1 → F (Ξ w) = (s : ℂ) * (Fs b + A * G w) := by
    intro w _
    dsimp [Ξ, G, Fs]
    push_cast
    field_simp [hsC_ne, hA_ne]
    ring
  have hF_inj : InjOn F U := by
    intro z₁ hz₁ z₂ hz₂ hEq
    have hw₁ : Ψ z₁ ∈ ball (0 : ℂ) 1 := hS_sub hz₁.1.2
    have hw₂ : Ψ z₂ ∈ ball (0 : ℂ) 1 := hS_sub hz₂.1.2
    have heq₁ : F z₁ = (s : ℂ) * (Fs b + A * G (Ψ z₁)) := by
      rw [← hΞΨ hz₁.1.1, hFΞ hw₁, hΨΞ hw₁]
    have heq₂ : F z₂ = (s : ℂ) * (Fs b + A * G (Ψ z₂)) := by
      rw [← hΞΨ hz₂.1.1, hFΞ hw₂, hΨΞ hw₂]
    rw [heq₁, heq₂] at hEq
    have hEq2 : Fs b + A * G (Ψ z₁) = Fs b + A * G (Ψ z₂) := mul_left_cancel₀ hsC_ne hEq
    have hEq3 : G (Ψ z₁) = G (Ψ z₂) := mul_left_cancel₀ hA_ne (add_left_cancel hEq2)
    have hΨ_eq : Ψ z₁ = Ψ z₂ := hG_inj hz₁.1.2 hz₂.1.2 hEq3
    rw [← hΞΨ hz₁.1.1, ← hΞΨ hz₂.1.1, hΨ_eq]
  have hFU_eq : F '' U = ball x₀ (s * B) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz.2
    · intro hy
      rw [mem_ball, dist_eq_norm] at hy
      let wG : ℂ := ((s : ℂ) * A)⁻¹ * (y - (s : ℂ) * Fs b)
      have hwG_mem : wG ∈ ball c B := by
        rw [mem_ball, dist_eq_norm]
        have hsub : wG - c = ((s : ℂ) * A)⁻¹ * (y - x₀) := by
          dsimp [wG, x₀]
          field_simp [hsC_ne, hA_ne]
          ring
        have hM_pos : 0 < M := by linarith
        rw [hsub, norm_mul, norm_inv, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hs0.le, hA_norm]
        calc (s * M)⁻¹ * ‖y - x₀‖ < (s * M)⁻¹ * (s * B) :=
              mul_lt_mul_of_pos_left hy (inv_pos.mpr (mul_pos hs0 hM_pos))
          _ = B / M := by field_simp [hs0.ne', hM_pos.ne']
          _ ≤ B / 1 := div_le_div_of_nonneg_left hB.le zero_lt_one hM_ge_one
          _ = B := div_one B
      rw [← hGS_eq] at hwG_mem
      rcases hwG_mem with ⟨w, hwS, hGw⟩
      have hw_ball : w ∈ ball (0 : ℂ) 1 := hS_sub hwS
      refine ⟨Ξ w, ⟨⟨hΞ_mem_s hw_ball, ?_⟩, ?_⟩, ?_⟩
      · rwa [hΨΞ hw_ball]
      · have hFy : F (Ξ w) = y := by
          rw [hFΞ hw_ball, hGw]
          dsimp [wG]
          field_simp [hsC_ne, hA_ne]
          ring
        rw [hFy, mem_ball, dist_eq_norm]
        exact hy
      · rw [hFΞ hw_ball, hGw]
        dsimp [wG]
        field_simp [hsC_ne, hA_ne]
        ring
  exact ⟨U, hU_open, hU_sub, x₀, hFU_eq, hF_inj⟩

/-- **Schlicht-Disk Criterion** (Lemma 2.3): if `G` is holomorphic on `ball 0 1` with `G 0 = 0`,
`deriv G 0 = 1`, and `0 < (deriv G z).re` for all `z ∈ ball 0 r` (`0 < r < 1`), and if a center
`c : ℂ` satisfies `‖c‖ < r_min` where `r_min` bounds every radial integral from below and `ρ > 0`
bounds every shifted radial integral `(∫_0^r Re G'(t u) dt) - Re(c * star u)` from below on the
unit circle `u ∈ sphere 0 1`, then `G` maps an open subset `S ⊆ ball 0 1` injectively onto
`ball c ρ`. -/
theorem schlicht_disk_of_pos_re_deriv {G : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G (ball 0 1)) (hG0 : G 0 = 0) (hdG0 : deriv G 0 = 1)
    {r ρ r_min : ℝ} {c : ℂ}
    (hr0 : 0 < r) (hr1 : r < 1) (hρ : 0 < ρ) (hc : ‖c‖ < r_min)
    (hpos : ∀ z ∈ ball (0 : ℂ) r, 0 < (deriv G z).re)
    (hmin : ∀ u ∈ sphere (0 : ℂ) 1,
      r_min ≤ ∫ t in (0 : ℝ)..r, (deriv G ((t : ℂ) * u)).re)
    (hshift : ∀ u ∈ sphere (0 : ℂ) 1,
      ρ ≤ (∫ t in (0 : ℝ)..r, (deriv G ((t : ℂ) * u)).re) - (c * star u).re) :
    ∃ S, IsOpen S ∧ S ⊆ ball 0 1 ∧ G '' S = ball c ρ ∧ InjOn G S := by
  have hr_sub : ball (0 : ℂ) r ⊆ ball (0 : ℂ) 1 := ball_subset_ball hr1.le
  have hcl_sub : closedBall (0 : ℂ) r ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball hr1
  have han : AnalyticOnNhd ℂ G (ball 0 1) := hG.analyticOnNhd isOpen_ball
  have hdG_cont : ContinuousOn (deriv G) (ball 0 1) := han.deriv.continuousOn
  have hInj : InjOn G (ball 0 r) := by
    intro z₁ hz₁ z₂ hz₂ hEq
    by_contra hne
    have hv_ne : z₂ - z₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    let v : ℂ := z₂ - z₁
    have hv_sq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
    have hseg : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → z₁ + (t : ℂ) * v ∈ ball (0 : ℂ) r := by
      intro t ⟨ht0, ht1⟩
      have hcomb : z₁ + (t : ℂ) * v = (1 - t) • z₁ + t • z₂ := by
        dsimp [v]
        push_cast
        ring
      rw [hcomb]
      exact (convex_ball (0 : ℂ) r) hz₁ hz₂ (sub_nonneg.mpr ht1) ht0 (by ring)
    let g : ℝ → ℝ := fun t => (star v * G (z₁ + (t : ℂ) * v)).re
    let g' : ℝ → ℝ := fun t => ‖v‖ ^ 2 * (deriv G (z₁ + (t : ℂ) * v)).re
    have hg_deriv : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → HasDerivAt g (g' t) t := by
      intro t ht
      have hmem1 : z₁ + (t : ℂ) * v ∈ ball (0 : ℂ) 1 := hr_sub (hseg ht)
      have hG_at : HasDerivAt G (deriv G (z₁ + (t : ℂ) * v)) (z₁ + (t : ℂ) * v) :=
        (hG.differentiableAt (isOpen_ball.mem_nhds hmem1)).hasDerivAt
      have hlin : HasDerivAt (fun x : ℝ => z₁ + (x : ℂ) * v) v t := by
        have h1 := ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const v).const_add z₁
        have heq : Complex.ofRealCLM 1 * v = v := by simp
        rw [heq] at h1
        exact h1
      have hc1 := (hG_at.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hlin
      change HasDerivAt (G ∘ fun x : ℝ => z₁ + (x : ℂ) * v)
        ((ContinuousLinearMap.toSpanSingleton ℂ (deriv G (z₁ + (t : ℂ) * v))) v) t at hc1
      rw [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at hc1
      have hc2 := hc1.const_mul (star v)
      have hc3 := (Complex.reCLM.hasFDerivAt
        (x := star v * G (z₁ + (t : ℂ) * v))).comp_hasDerivAt t hc2
      have hvv : star v * (v * deriv G (z₁ + (t : ℂ) * v)) =
          ((‖v‖ ^ 2 : ℝ) : ℂ) * deriv G (z₁ + (t : ℂ) * v) := by
        have hnorm_v : ((‖v‖ ^ 2 : ℝ) : ℂ) = star v * v := by
          rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm]
          rfl
        rw [hnorm_v, mul_assoc]
      have hre_eq : Complex.reCLM (star v * (v * deriv G (z₁ + (t : ℂ) * v))) = g' t := by
        change (star v * (v * deriv G (z₁ + (t : ℂ) * v))).re = g' t
        rw [hvv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [hre_eq] at hc3
      exact hc3
    have hg_cont : ContinuousOn g (Icc 0 1) :=
      fun _ ht => (hg_deriv ht).continuousAt.continuousWithinAt
    have hg01 : g 0 = g 1 := by
      change (star v * G (z₁ + ((0 : ℝ) : ℂ) * v)).re = (star v * G (z₁ + ((1 : ℝ) : ℂ) * v)).re
      have h0 : z₁ + ((0 : ℝ) : ℂ) * v = z₁ := by simp
      have h1 : z₁ + ((1 : ℝ) : ℂ) * v = z₂ := by dsimp [v]; simp
      rw [h0, h1, hEq]
    rcases exists_hasDerivAt_eq_zero zero_lt_one hg_cont hg01
        (fun _ ht => hg_deriv ⟨ht.1.le, ht.2.le⟩) with ⟨t₀, ht₀, hzero⟩
    have hgt : 0 < g' t₀ :=
      mul_pos hv_sq_pos (hpos _ (hseg ⟨ht₀.1.le, ht₀.2.le⟩))
    linarith
  let Ω : Set ℂ := G '' ball 0 r
  let K : Set ℂ := G '' closedBall 0 r
  have hΩ_open : IsOpen Ω := by
    rcases han.is_constant_or_isOpen (convex_ball (0 : ℂ) 1).isPreconnected with
      ⟨w₀, hconst⟩ | hopen
    · exfalso
      have hev : G =ᶠ[nhds (0 : ℂ)] fun _ => w₀ := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with z hz
        exact hconst z hz
      have hd0 : deriv G 0 = 0 := by
        rw [hev.deriv_eq]
        exact deriv_const (0 : ℂ) w₀
      rw [hdG0] at hd0
      exact one_ne_zero hd0
    · exact hopen (ball 0 r) hr_sub isOpen_ball
  have hK_closed : IsClosed K :=
    ((isCompact_closedBall (0 : ℂ) r).image_of_continuousOn (hG.continuousOn.mono hcl_sub)).isClosed
  have hΩ_sub_K : Ω ⊆ K := image_mono ball_subset_closedBall
  have hball_sub_Ω : ∀ {x₀ : ℂ} {R : ℝ}, x₀ ∈ Ω → 0 < R →
      (∀ w ∈ sphere (0 : ℂ) r, R ≤ ‖G w - x₀‖) → ball x₀ R ⊆ Ω := by
    intro x₀ R hx₀ hR hsph
    let D : Set ℂ := ball x₀ R
    have hDK_sub : D ∩ K ⊆ D ∩ Ω := by
      rintro y ⟨hyD, z, hz_cl, rfl⟩
      refine ⟨hyD, ?_⟩
      rw [mem_closedBall_zero_iff] at hz_cl
      rcases lt_or_eq_of_le hz_cl with hlt | heq
      · exact ⟨z, by rwa [mem_ball, dist_zero_right], rfl⟩
      · exfalso
        have hge : R ≤ ‖G z - x₀‖ := hsph z (by rwa [mem_sphere_zero_iff_norm])
        rw [mem_ball, dist_eq_norm] at hyD
        linarith
    intro y hyD
    by_contra hy_not_Ω
    have hy_not_K : y ∈ Kᶜ := by
      intro hyK
      exact hy_not_Ω (hDK_sub ⟨hyD, hyK⟩).2
    have hcover : D ⊆ (D ∩ Ω) ∪ Kᶜ := by
      intro w hwD
      by_cases hwK : w ∈ K
      · exact Or.inl (hDK_sub ⟨hwD, hwK⟩)
      · exact Or.inr hwK
    rcases (convex_ball x₀ R).isPreconnected (D ∩ Ω) (Kᶜ)
        (isOpen_ball.inter hΩ_open) hK_closed.isOpen_compl hcover
        ⟨x₀, mem_ball_self hR, mem_ball_self hR, hx₀⟩
        ⟨y, hyD, hy_not_K⟩ with ⟨w, _, hwDΩ, hwKc⟩
    exact hwKc (hΩ_sub_K hwDΩ.2)
  have hrad_proj : ∀ {w : ℂ}, w ∈ sphere (0 : ℂ) r →
      ∃ u ∈ sphere (0 : ℂ) 1,
        w = (r : ℂ) * u ∧
        (star u * G w).re = ∫ t in (0 : ℝ)..r, (deriv G ((t : ℂ) * u)).re := by
    intro w hw
    rw [mem_sphere_zero_iff_norm] at hw
    let u : ℂ := ((r⁻¹ : ℝ) : ℂ) * w
    have hu_norm : ‖u‖ = 1 := by
      change ‖((r⁻¹ : ℝ) : ℂ) * w‖ = 1
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr0.le), hw,
        inv_mul_cancel₀ hr0.ne']
    have hwu : w = (r : ℂ) * u := by
      dsimp [u]
      have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
      calc w = 1 * w := (one_mul w).symm
        _ = ((r : ℂ) * ((r⁻¹ : ℝ) : ℂ)) * w := by
            congr 1; push_cast; exact (mul_inv_cancel₀ hrC).symm
        _ = (r : ℂ) * (((r⁻¹ : ℝ) : ℂ) * w) := mul_assoc _ _ _
    refine ⟨u, by rwa [mem_sphere_zero_iff_norm], hwu, ?_⟩
    let h_rad : ℝ → ℝ := fun t => (star u * G ((t : ℂ) * u)).re
    let h_rad' : ℝ → ℝ := fun t => (deriv G ((t : ℂ) * u)).re
    have h_deriv : ∀ t ∈ uIcc (0 : ℝ) r, HasDerivAt h_rad (h_rad' t) t := by
      intro t ht
      rw [uIcc_of_le hr0.le] at ht
      have htu_mem : (t : ℂ) * u ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg ht.1, hu_norm, mul_one]
        linarith [ht.2]
      have hG_at : HasDerivAt G (deriv G ((t : ℂ) * u)) ((t : ℂ) * u) :=
        (hG.differentiableAt (isOpen_ball.mem_nhds htu_mem)).hasDerivAt
      have hlin : HasDerivAt (fun x : ℝ => (x : ℂ) * u) u t := by
        have h1 := (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const u
        have heq : Complex.ofRealCLM 1 * u = u := by simp
        rw [heq] at h1
        exact h1
      have hc1 := (hG_at.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hlin
      change HasDerivAt (G ∘ fun x : ℝ => (x : ℂ) * u)
        ((ContinuousLinearMap.toSpanSingleton ℂ (deriv G ((t : ℂ) * u))) u) t at hc1
      rw [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at hc1
      have hc2 := hc1.const_mul (star u)
      have hc3 := (Complex.reCLM.hasFDerivAt
        (x := star u * G ((t : ℂ) * u))).comp_hasDerivAt t hc2
      have huu : star u * (u * deriv G ((t : ℂ) * u)) = deriv G ((t : ℂ) * u) := by
        have h1 : star u * u = 1 := by
          have : ((‖u‖ ^ 2 : ℝ) : ℂ) = star u * u := by
            rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm]
            rfl
          rw [← this, hu_norm]
          norm_num
        rw [← mul_assoc, h1, one_mul]
      have hre_eq : Complex.reCLM (star u * (u * deriv G ((t : ℂ) * u))) = h_rad' t := by
        change (star u * (u * deriv G ((t : ℂ) * u))).re = h_rad' t
        rw [huu]
      rw [hre_eq] at hc3
      exact hc3
    have h_cont : ContinuousOn h_rad' (uIcc (0 : ℝ) r) := by
      rw [uIcc_of_le hr0.le]
      have hmap_cont : ContinuousOn (fun t : ℝ => (t : ℂ) * u) (Icc 0 r) :=
        (Complex.continuous_ofReal.continuousOn).mul continuousOn_const
      have hmap_sub : MapsTo (fun t : ℝ => (t : ℂ) * u) (Icc 0 r) (ball 0 1) := by
        intro t ht
        rw [mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg ht.1, hu_norm, mul_one]
        linarith [ht.2]
      exact Complex.continuous_re.comp_continuousOn (hdG_cont.comp hmap_cont hmap_sub)
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv
      (h_cont.intervalIntegrable)
    have hr0_val : h_rad 0 = 0 := by simp [h_rad, hG0]
    have hrr_val : h_rad r = (star u * G w).re := by simp [h_rad, ← hwu]
    linarith
  have h0_mem_Ω : (0 : ℂ) ∈ Ω := ⟨0, mem_ball_self hr0, hG0⟩
  have hrmin_pos : 0 < r_min := lt_of_le_of_lt (norm_nonneg c) hc
  have hc_mem_Ω : c ∈ Ω := by
    have hsub0 : ball (0 : ℂ) r_min ⊆ Ω := by
      refine hball_sub_Ω h0_mem_Ω hrmin_pos ?_
      intro w hw
      rcases hrad_proj hw with ⟨u, hu_sph, _, hproj⟩
      have hu_norm : ‖u‖ = 1 := by rwa [mem_sphere_zero_iff_norm] at hu_sph
      rw [sub_zero]
      calc r_min ≤ ∫ t in (0 : ℝ)..r, (deriv G ((t : ℂ) * u)).re := hmin u hu_sph
        _ = (star u * G w).re := hproj.symm
        _ ≤ ‖star u * G w‖ := Complex.re_le_norm _
        _ = ‖G w‖ := by rw [norm_mul, norm_star, hu_norm, one_mul]
    exact hsub0 (by rwa [mem_ball, dist_zero_right])
  have hball_c_sub : ball c ρ ⊆ Ω := by
    refine hball_sub_Ω hc_mem_Ω hρ ?_
    intro w hw
    rcases hrad_proj hw with ⟨u, hu_sph, _, hproj⟩
    have hu_norm : ‖u‖ = 1 := by rwa [mem_sphere_zero_iff_norm] at hu_sph
    have hc_re : (star u * c).re = (c * star u).re := by rw [mul_comm]
    calc ρ ≤ (∫ t in (0 : ℝ)..r, (deriv G ((t : ℂ) * u)).re) - (c * star u).re :=
          hshift u hu_sph
      _ = (star u * G w).re - (star u * c).re := by rw [hproj, hc_re]
      _ = (star u * (G w - c)).re := by rw [mul_sub, Complex.sub_re]
      _ ≤ ‖star u * (G w - c)‖ := Complex.re_le_norm _
      _ = ‖G w - c‖ := by rw [norm_mul, norm_star, hu_norm, one_mul]
  let S : Set ℂ := {z ∈ ball (0 : ℂ) r | G z ∈ ball c ρ}
  have hS_open : IsOpen S := by
    rw [Metric.isOpen_iff]
    intro z ⟨hz_r, hz_G⟩
    have h1 : ∀ᶠ y in nhds z, y ∈ ball (0 : ℂ) r := isOpen_ball.mem_nhds hz_r
    have hG_contAt : ContinuousAt G z :=
      (hG.differentiableAt (isOpen_ball.mem_nhds (hr_sub hz_r))).continuousAt
    have h2 : ∀ᶠ y in nhds z, G y ∈ ball c ρ := hG_contAt.eventually (isOpen_ball.mem_nhds hz_G)
    exact Metric.eventually_nhds_iff.mp (h1.and h2)
  have hS_sub : S ⊆ ball (0 : ℂ) 1 := fun _ hz => hr_sub hz.1
  have hGS_eq : G '' S = ball c ρ := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz.2
    · intro hy
      rcases hball_c_sub hy with ⟨z, hz_r, rfl⟩
      exact ⟨z, ⟨hz_r, hy⟩, rfl⟩
  exact ⟨S, hS_open, hS_sub, hGS_eq, hInj.mono (fun _ hz => hz.1)⟩

/-- **Ahlfors's Lower Bound for Bloch's Constant** (1938): $\frac{\sqrt{3}}{4} \le \mathcal{B}$. -/
theorem ahlfors_bloch_lower_bound : Real.sqrt 3 / 4 ≤ blochConstant := by
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let Λ : ℝ → ℝ := fun t => t * (1 - 2 * t / Real.sqrt 3) / (1 - t / Real.sqrt 3) ^ 2
  have hΛ_deriv : ∀ {t : ℝ}, t < Real.sqrt 3 →
      HasDerivAt Λ ((1 - Real.sqrt 3 * t) / (1 - t / Real.sqrt 3) ^ 3) t := by
    intro t ht
    have hden_pos : 0 < 1 - t / Real.sqrt 3 := by
      have : t / Real.sqrt 3 < 1 := (div_lt_one hs3_pos).mpr ht
      linarith
    have hnum_d :=
      (hasDerivAt_id t).mul
        ((hasDerivAt_const t (1 : ℝ)).sub (((hasDerivAt_id t).const_mul 2).div_const (Real.sqrt 3)))
    have hbase_d : HasDerivAt (fun x : ℝ => 1 - x / Real.sqrt 3) (0 - 1 / Real.sqrt 3) t :=
      (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).div_const (Real.sqrt 3))
    have hden_d : HasDerivAt (fun x : ℝ => (1 - x / Real.sqrt 3) ^ 2)
        (2 * (1 - t / Real.sqrt 3) * (-1 / Real.sqrt 3)) t := by
      convert hbase_d.pow 2 using 1
      ring
    have hden_ne : (1 - t / Real.sqrt 3) ^ 2 ≠ 0 := pow_ne_zero 2 hden_pos.ne'
    have hq := hnum_d.div hden_d hden_ne
    change HasDerivAt Λ _ t at hq
    convert hq using 1
    simp only [Pi.mul_apply, Pi.sub_apply, id_eq]
    have hs3_cube : (Real.sqrt 3) ^ 3 = 3 * Real.sqrt 3 := by
      calc (Real.sqrt 3) ^ 3 = (Real.sqrt 3) ^ 2 * Real.sqrt 3 := by ring
        _ = 3 * Real.sqrt 3 := by rw [hs3_sq]
    field_simp [hden_pos.ne', hs3_pos.ne']
    ring_nf
    rw [hs3_cube, hs3_sq]
    ring
  have h_for_r : ∀ r ∈ Ioo (0 : ℝ) (1 / Real.sqrt 3), Λ r ≤ blochConstant := by
    intro r ⟨hr0, hr_lt⟩
    have hr_lt_s3 : r < Real.sqrt 3 := by
      have : 1 / Real.sqrt 3 < Real.sqrt 3 := by
        rw [div_lt_iff₀ hs3_pos, ← sq, hs3_sq]; norm_num
      linarith
    have hr1 : r < 1 := by
      have : 1 / Real.sqrt 3 < 1 := by
        rw [div_lt_one hs3_pos]
        rw [show (1 : ℝ) = Real.sqrt 1 by simp]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    have hΛr_pos : 0 < Λ r := by
      dsimp [Λ]
      have h1 : 2 * r / Real.sqrt 3 < 2 / 3 := by
        have h2 : 2 * r < 2 / Real.sqrt 3 := by
          calc 2 * r < 2 * (1 / Real.sqrt 3) := by linarith
            _ = 2 / Real.sqrt 3 := by ring
        calc 2 * r / Real.sqrt 3 < (2 / Real.sqrt 3) / Real.sqrt 3 :=
              div_lt_div_of_pos_right h2 hs3_pos
          _ = 2 / 3 := by rw [div_div, ← sq, hs3_sq]
      have h2 : 0 < 1 - r / Real.sqrt 3 := by
        have : r / Real.sqrt 3 < 1 := (div_lt_one hs3_pos).mpr hr_lt_s3
        linarith
      have h3 : 0 < 1 - 2 * r / Real.sqrt 3 := by linarith
      positivity
    refine le_blochConstant_of_normalized hΛr_pos ?_
    intro G hG hG0 hf_norm
    have h_int_ge : ∀ u ∈ sphere (0 : ℂ) 1,
        Λ r ≤ ∫ t in (0 : ℝ)..r, (deriv G ((t : ℂ) * u)).re := by
      intro u hu_sph
      have hu_norm : ‖u‖ = 1 := by rwa [mem_sphere_zero_iff_norm] at hu_sph
      have h_ftc : ∫ t in (0 : ℝ)..r, (1 - Real.sqrt 3 * t) / (1 - t / Real.sqrt 3) ^ 3 = Λ r := by
        have hd : ∀ t ∈ uIcc (0 : ℝ) r,
            HasDerivAt Λ ((1 - Real.sqrt 3 * t) / (1 - t / Real.sqrt 3) ^ 3) t := by
          intro t ht
          rw [uIcc_of_le hr0.le] at ht
          exact hΛ_deriv (lt_of_le_of_lt ht.2 hr_lt_s3)
        have hcont_low : ContinuousOn
            (fun t : ℝ => (1 - Real.sqrt 3 * t) / (1 - t / Real.sqrt 3) ^ 3) (uIcc (0 : ℝ) r) := by
          rw [uIcc_of_le hr0.le]
          refine ContinuousOn.div (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
            ((continuousOn_const.sub (continuousOn_id.div_const _)).pow 3) ?_
          intro t ht
          have hlt : t / Real.sqrt 3 < 1 := (div_lt_one hs3_pos).mpr (lt_of_le_of_lt ht.2 hr_lt_s3)
          exact pow_ne_zero 3 (by linarith)
        have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont_low.intervalIntegrable
        have hΛ0 : Λ 0 = 0 := by simp [Λ]
        linarith
      rw [← h_ftc]
      have hcont_low : ContinuousOn
          (fun t : ℝ => (1 - Real.sqrt 3 * t) / (1 - t / Real.sqrt 3) ^ 3) (Icc (0 : ℝ) r) := by
        refine ContinuousOn.div (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
          ((continuousOn_const.sub (continuousOn_id.div_const _)).pow 3) ?_
        intro t ht
        have hlt : t / Real.sqrt 3 < 1 := (div_lt_one hs3_pos).mpr (lt_of_le_of_lt ht.2 hr_lt_s3)
        exact pow_ne_zero 3 (by linarith)
      have hcont_hi : ContinuousOn (fun t : ℝ => (deriv G ((t : ℂ) * u)).re) (Icc (0 : ℝ) r) := by
        have hmap_cont : ContinuousOn (fun t : ℝ => (t : ℂ) * u) (Icc 0 r) :=
          (Complex.continuous_ofReal.continuousOn).mul continuousOn_const
        have hmap_sub : MapsTo (fun t : ℝ => (t : ℂ) * u) (Icc 0 r) (ball 0 1) := by
          intro t ht
          rw [mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg ht.1, hu_norm, mul_one]
          linarith [ht.2]
        exact Complex.continuous_re.comp_continuousOn
          (hf_norm.differentiableOn.continuousOn.comp hmap_cont hmap_sub)
      refine intervalIntegral.integral_mono_on hr0.le
        (hcont_low.intervalIntegrable_of_Icc hr0.le)
        (hcont_hi.intervalIntegrable_of_Icc hr0.le) ?_
      intro t ht
      have htu_mem : (t : ℂ) * u ∈ ball (0 : ℂ) (1 / Real.sqrt 3) := by
        rw [mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg ht.1, hu_norm, mul_one]
        exact lt_of_le_of_lt ht.2 hr_lt
      have hbonk := bonk_re_lower_bound hf_norm htu_mem
      rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1, hu_norm, mul_one] at hbonk
    rcases schlicht_disk_of_pos_re_deriv hG hG0 hf_norm.map_zero hr0 hr1 hΛr_pos
        (by simpa using hΛr_pos : ‖(0 : ℂ)‖ < Λ r)
        (fun z hz => bonk_re_pos hf_norm (ball_subset_ball hr_lt.le hz))
        h_int_ge
        (fun u hu => by simpa using h_int_ge u hu) with ⟨S, hSo, hSs, hGS, hGi⟩
    exact ⟨S, hSo, hSs, 0, hGS, hGi⟩
  have htend_Λ : Tendsto Λ (nhdsWithin (1 / Real.sqrt 3) (Iio (1 / Real.sqrt 3)))
      (nhds (Real.sqrt 3 / 4)) := by
    have hcont : ContinuousAt Λ (1 / Real.sqrt 3) := by
      dsimp [Λ]
      refine ContinuousAt.div
        (continuousAt_id.mul (continuousAt_const.sub ((continuousAt_id.const_mul 2).div_const _)))
        ((continuousAt_const.sub (continuousAt_id.div_const _)).pow 2) ?_
      have : (1 : ℝ) - (1 / Real.sqrt 3) / Real.sqrt 3 = 2 / 3 := by
        rw [div_div, ← sq, hs3_sq]; norm_num
      rw [this]; norm_num
    have hval : Λ (1 / Real.sqrt 3) = Real.sqrt 3 / 4 := by
      dsimp [Λ]
      have h1 : (1 / Real.sqrt 3) / Real.sqrt 3 = 1 / 3 := by
        rw [div_div, ← sq, hs3_sq]
      have h2 : 2 * (1 / Real.sqrt 3) / Real.sqrt 3 = 2 / 3 := by
        rw [mul_one_div, div_div, ← sq, hs3_sq]
      rw [h1, h2]
      field_simp [hs3_pos.ne']
      linarith [hs3_sq]
    rw [← hval]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ r in nhdsWithin (1 / Real.sqrt 3) (Iio (1 / Real.sqrt 3)), Λ r ≤ blochConstant := by
    filter_upwards [Ioo_mem_nhdsLT (div_pos zero_lt_one hs3_pos)] with r hr
    exact h_for_r r hr
  exact le_of_tendsto htend_Λ hev

/-- Ahlfors's lower bound transferred to Landau's constant: $\frac{\sqrt{3}}{4} \le \mathcal{L}$. -/
theorem ahlfors_landau_lower_bound : Real.sqrt 3 / 4 ≤ landauConstant :=
  ahlfors_bloch_lower_bound.trans blochConstant_le_landauConstant

end TruthMines.Results.BlochAndLandauConstants
