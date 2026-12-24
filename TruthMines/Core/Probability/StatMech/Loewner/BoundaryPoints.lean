module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.Prod
public import TruthMines.Core.Probability.StatMech.Loewner.Chain
public import TruthMines.Core.Probability.StatMech.Loewner.ExitTime

/-!
# Loewner hulls near the real line

Let `U` be a continuous driving function with the hulls `K_t`. The Loewner equation can also be
solved for a real point `x ≠ U_0`. The trajectory of `x` stays on the real line, and it ends when it
meets `U`. The main theorem characterizes membership in the closure of the hulls by finite lifetime:
`x` is in the closure of `K_t` if and only if the trajectory of `x` does not exist up to time `t`
(`mem_closure_loewnerHull_iff`).

One direction is the continuity of solutions in the starting point. For the other direction, suppose
that the trajectory of `x` meets `U` before or at time `t`, but a half-disc `D` about `x` does not
meet `K_t`. By Harnack's inequality `Im g_t(z) ≥ c Im z` near `x`. So `g_s` is Lipschitz near `x`,
uniformly for `s ≤ t`, and `∫₀ᵗ 2 / |g_s(z) - U_s|² ds ≤ log (1 / c)`. By Cauchy's theorem for
rectangles the real part of `g_s` increases along horizontal lines near `x`, up to a small error. So
for all times `s` in an interval and each small `η > 0`, the point `U_s` is within distance `η` of
the image under `g_s` of the horizontal segment at height `η` near `x`. Hence the mean over this
segment of the integral above is at least a constant times `1 / η`, which is a contradiction.

References:
- G. F. Lawler, *Conformally Invariant Processes in the Plane*, Mathematical Surveys and
  Monographs 114, AMS, 2005, Sections 4.1 and 6.2.
- N. Berestycki, J. R. Norris, *Lectures on Schramm–Loewner Evolution*, 2016, Proposition 8.4
  (stated there for `t > 0`; proved here for all `t ≥ 0` and `x ≠ U_0`).
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open Set Filter Topology MeasureTheory
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)

variable {U : ℝ → ℝ} {s t m x : ℝ} {z w : ℂ} {u v : ℝ → ℂ}

/-! ## Trajectories and their end -/

/-- Seen from the driving function, a trajectory solves an equation with additive noise. -/
theorem IsNoiseSolution.isLoewnerTrajectory {Z : ℝ → ℂ} (ht : 0 ≤ t)
    (hZ : IsNoiseSolution (fun x : ℂ ↦ 2 / x) (fun r ↦ -((U r - U 0 : ℝ) : ℂ)) t (z - U 0) Z)
    (h0 : ∀ s ∈ Icc 0 t, Z s ≠ 0) : IsLoewnerTrajectory U t z (fun s ↦ Z s + U s) where
  apply_zero := by
    rw [hZ.eq_add 0 ⟨le_rfl, ht⟩]
    simp
  ne s hs h := h0 s hs (by simpa using h)
  hasDerivWithinAt s hs := by
    have h1 := (hZ.hasDerivWithinAt (continuousOn_const.div hZ.continuousOn h0) hs).add_const
      (U 0 : ℂ)
    simp only [add_sub_cancel_right]
    refine h1.congr_of_mem (fun r _ ↦ ?_) hs
    push_cast
    ring

/-- A trajectory which starts at distance at least `m` from `U` exists until it is at distance `m`
from `U`, or up to a given time. -/
theorem exists_isLoewnerTrajectory_exit (hU : Continuous U) (ht : 0 ≤ t) (hm : 0 < m)
    (hz : m ≤ ‖z - U 0‖) :
    ∃ s ∈ Icc 0 t, ∃ u, IsLoewnerTrajectory U s z u ∧ (∀ r ∈ Icc 0 s, m ≤ ‖u r - U r‖) ∧
      (s = t ∨ ‖u s - U s‖ = m) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := fun r ↦ U r - U 0) (s := Icc 0 t) (by fun_prop)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, ht⟩)
  set R := ‖z - U 0‖ + 2 / m * t + C + 1 with hR
  have hRz : ‖z - U 0‖ ≤ R := by
    have : 0 ≤ 2 / m * t := by positivity
    linarith
  let K : Set ℂ := {x | m ≤ ‖x‖ ∧ ‖x‖ ≤ R}
  have hK : IsCompact K := by
    refine (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)) fun x hx ↦ ?_
    simpa using hx.2
  have hfr {x : ℂ} (hx : x ∈ frontier K) : ‖x‖ = m ∨ ‖x‖ = R := by
    have h1 : x ∈ K := hK.isClosed.frontier_subset hx
    by_contra! h2
    have h3 : x ∈ {y : ℂ | m < ‖y‖ ∧ ‖y‖ < R} := ⟨h1.1.lt_of_ne h2.1.symm, h1.2.lt_of_ne h2.2⟩
    have h4 : x ∈ interior K := interior_maximal (t := {y : ℂ | m < ‖y‖ ∧ ‖y‖ < R}) (s := K)
      (fun y hy ↦ And.intro (le_of_lt hy.1) (le_of_lt hy.2))
      ((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)) h3
    exact hx.2 h4
  have hdiv : ContDiffOn ℝ 1 (fun x : ℂ ↦ 2 / x) {x | x ≠ 0} := by
    simp only [div_eq_mul_inv]
    exact contDiffOn_const.mul (contDiffOn_id.inv fun x hx ↦ hx)
  obtain ⟨s, hs, Z, hZ, hZK, hZs⟩ := exists_isNoiseSolution_exit (b := fun x : ℂ ↦ 2 / x)
    (β := fun r ↦ -((U r - U 0 : ℝ) : ℂ)) (z := z - U 0) isOpen_ne hK
    (Ω := {x : ℂ | x ≠ 0}) (fun x hx h ↦ by
      have := hx.1
      rw [h, norm_zero] at this
      exact absurd this (not_le.2 hm))
    hdiv (by fun_prop) (by simp) ⟨hz, hRz⟩ ht
  have h0 (r : ℝ) (hr : r ∈ Icc 0 s) : Z r ≠ 0 := norm_pos_iff.1 (hm.trans_le (hZK r hr).1)
  refine ⟨s, hs, _, hZ.isLoewnerTrajectory hs.1 h0, fun r hr ↦ by simpa using (hZK r hr).1, ?_⟩
  refine hZs.imp_right fun h ↦ ?_
  simp only [add_sub_cancel_right]
  refine (hfr h).resolve_right fun h1 ↦ ?_
  have h2 : ‖Z s‖ ≤ ‖z - U 0‖ + 2 / m * s + C := by
    rw [hZ.eq_add s ⟨hs.1, le_rfl⟩]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl ?_)) ?_)
    · refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 / m)
        fun r hr ↦ ?_).trans_eq (by rw [sub_zero, abs_of_nonneg hs.1])
      rw [uIoc_of_le hs.1] at hr
      rw [norm_div, Complex.norm_ofNat]
      gcongr
      exact (hZK r ⟨hr.1.le, hr.2⟩).1
    · rw [norm_neg, Complex.norm_real]
      exact hC s hs
  have h3 : 2 / m * s ≤ 2 / m * t := by gcongr; exact hs.2
  linarith

namespace IsLoewnerTrajectory

/-- An upper bound for the distance of two trajectories. -/
theorem norm_sub_le (hu : IsLoewnerTrajectory U t z u) (hv : IsLoewnerTrajectory U t w v)
    (hU : Continuous U) (hs : s ∈ Icc 0 t) :
    ‖u s - v s‖ ≤ ‖z - w‖ * Real.exp (((∫ r in (0 : ℝ)..s, 2 / ‖u r - U r‖ ^ 2) +
      ∫ r in (0 : ℝ)..s, 2 / ‖v r - U r‖ ^ 2) / 2) := by
  have hsub : uIcc 0 s ⊆ Icc 0 t := by
    rw [uIcc_of_le hs.1]
    exact Icc_subset_Icc_right hs.2
  have hi {z : ℂ} {u : ℝ → ℂ} (hu : IsLoewnerTrajectory U t z u) :
      IntervalIntegrable (fun r ↦ 2 / ‖u r - U r‖ ^ 2) volume 0 s := by
    refine ContinuousOn.intervalIntegrable (ContinuousOn.mono ?_ hsub)
    refine continuousOn_const.div ?_ fun r hr ↦ by simpa using hu.sub_ne_zero hr
    exact ((hu.continuousOn.sub (Complex.continuous_ofReal.comp hU).continuousOn).norm).pow 2
  rw [hu.sub_eq hv hU hs, norm_mul]
  gcongr
  rw [Complex.norm_exp]
  gcongr
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_neg, ← intervalIntegral.integral_add (hi hu) (hi hv),
    ← intervalIntegral.integral_div]
  refine intervalIntegral.norm_integral_le_of_norm_le hs.1 (ae_of_all _ fun r _ ↦ ?_)
    (((hi hu).add (hi hv)).div_const 2)
  rw [norm_div, norm_mul, Complex.norm_ofNat]
  set a := ‖u r - U r‖
  set b := ‖v r - U r‖
  have h1 := sq_nonneg (a⁻¹ - b⁻¹)
  calc 2 / (a * b) = 2 * (a⁻¹ * b⁻¹) := by rw [div_eq_mul_inv, mul_inv]
    _ ≤ (a⁻¹) ^ 2 + (b⁻¹) ^ 2 := by linarith
    _ = (2 / a ^ 2 + 2 / b ^ 2) / 2 := by
      rw [inv_pow, inv_pow]
      ring

/-- The points close to the starting point of a trajectory have trajectories up to the same
time. -/
theorem exists_forall_norm_sub_lt (hu : IsLoewnerTrajectory U t z u) (hU : Continuous U)
    (ht : 0 ≤ t) : ∃ ε > 0, ∀ w, ‖w - z‖ < ε → ∃ v, IsLoewnerTrajectory U t w v := by
  have hc : ContinuousOn (fun r ↦ ‖u r - U r‖) (Icc 0 t) :=
    (hu.continuousOn.sub (Complex.continuous_ofReal.comp hU).continuousOn).norm
  obtain ⟨q, hq, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 ht) hc
  set m := ‖u q - U q‖ with hm
  have hm0 : 0 < m := norm_pos_iff.2 (hu.sub_ne_zero hq)
  have hmin' (r : ℝ) (hr : r ∈ Icc 0 t) : m ≤ ‖u r - U r‖ := hmin hr
  refine ⟨min (m / 2) (m / 2 * Real.exp (-(4 / m ^ 2 * t))), by positivity, fun w hw ↦ ?_⟩
  have h0 := hmin' 0 ⟨le_rfl, ht⟩
  rw [hu.apply_zero] at h0
  have hw1 := hw.trans_le (min_le_left _ _)
  have hw2 := hw.trans_le (min_le_right _ _)
  obtain ⟨s, hs, v, hv, hvm, hvs⟩ := exists_isLoewnerTrajectory_exit (z := w) hU ht (half_pos hm0)
    (by
      have := norm_sub_le_norm_sub_add_norm_sub z w (U 0 : ℂ)
      rw [norm_sub_rev z w] at this
      linarith)
  rcases hvs with rfl | hvs
  · exact ⟨v, hv⟩
  exfalso
  have h1 : ‖v s - u s‖ < m / 2 := by
    rw [hv.sub_eq (hu.mono hs.2) hU ⟨hs.1, le_rfl⟩, norm_mul]
    have h2 : ‖Complex.exp (-∫ r in (0 : ℝ)..s, 2 / ((v r - U r) * (u r - U r)))‖ ≤
        Real.exp (4 / m ^ 2 * t) := by
      rw [Complex.norm_exp]
      gcongr
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_neg]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 4 / m ^ 2)
        fun r hr ↦ ?_).trans ?_
      · rw [uIoc_of_le hs.1] at hr
        rw [norm_div, norm_mul, Complex.norm_ofNat]
        have h3 := hvm r ⟨hr.1.le, hr.2⟩
        have h4 := hmin' r ⟨hr.1.le, hr.2.trans hs.2⟩
        calc 2 / (‖v r - U r‖ * ‖u r - U r‖) ≤ 2 / (m / 2 * m) := by gcongr
          _ = 4 / m ^ 2 := by field_simp; norm_num
      · rw [sub_zero, abs_of_nonneg hs.1]
        gcongr
        exact hs.2
    calc ‖w - z‖ * ‖Complex.exp (-∫ r in (0 : ℝ)..s, 2 / ((v r - U r) * (u r - U r)))‖ ≤
        ‖w - z‖ * Real.exp (4 / m ^ 2 * t) := by gcongr
      _ < m / 2 * Real.exp (-(4 / m ^ 2 * t)) * Real.exp (4 / m ^ 2 * t) := by gcongr
      _ = m / 2 := by rw [mul_assoc, ← Real.exp_add]; simp
  have h2 := norm_sub_le_norm_sub_add_norm_sub (u s) (v s) (U s : ℂ)
  rw [norm_sub_rev (u s) (v s)] at h2
  linarith [hmin' s hs]

end IsLoewnerTrajectory

/-- If a trajectory does not exist up to time `t`, then it is close to `U` in a time interval. -/
theorem exists_forall_norm_sub_le_of_not_exists (hU : Continuous U) (ht : 0 ≤ t) (hm : 0 < m)
    (hz : m < ‖z - U 0‖) (h : ¬ ∃ u, IsLoewnerTrajectory U t z u) :
    ∃ s₀ s₁, 0 ≤ s₀ ∧ s₀ < s₁ ∧ s₁ ≤ t ∧ ∃ u, IsLoewnerTrajectory U s₁ z u ∧
      ∀ r ∈ Icc s₀ s₁, ‖u r - U r‖ ≤ m := by
  obtain ⟨s, hs, u, hu, -, hus⟩ := exists_isLoewnerTrajectory_exit hU ht (half_pos hm)
    (z := z) (by linarith)
  replace hus := hus.resolve_left fun h1 ↦ h ⟨u, h1 ▸ hu⟩
  have hs0 : 0 < s := by
    refine hs.1.lt_of_ne fun h1 ↦ ?_
    rw [← h1, hu.apply_zero] at hus
    linarith
  have hc : ContinuousWithinAt (fun r ↦ ‖u r - U r‖) (Icc 0 s) s :=
    (hu.continuousOn.sub (Complex.continuous_ofReal.comp hU).continuousOn).norm s ⟨hs.1, le_rfl⟩
  have h1 : ∀ᶠ r in 𝓝[Icc 0 s] s, ‖u r - U r‖ < m :=
    hc.eventually_lt_const (show ‖u s - U s‖ < m by rw [hus]; linarith)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 h1
  refine ⟨max 0 (s - δ / 2), s, le_max_left _ _, max_lt hs0 (by linarith), hs.2, u, hu,
    fun r hr ↦ le_of_lt (hball ⟨?_, (le_max_left _ _).trans hr.1, hr.2⟩)⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith [hr.1, hr.2, le_max_right 0 (s - δ / 2)]

/-! ## A holomorphic function with positive imaginary part near a segment of the real line -/

section HalfDisc

variable {F : ℂ → ℂ} {ε : ℝ}

/-- **Harnack's inequality** at the boundary: if `F` is a holomorphic map of a half-disc about `x`
into the upper half-plane, then `Im F(z) ≥ c Im z` near `x` for some `c > 0`. -/
theorem exists_mul_im_le (hε : 0 < ε)
    (hF : DifferentiableOn ℂ F (Metric.ball x ε ∩ upperHalfPlaneSet))
    (hm : MapsTo F (Metric.ball x ε ∩ upperHalfPlaneSet) upperHalfPlaneSet) :
    ∃ c, 0 < c ∧ c ≤ 1 ∧ ∀ z : ℂ, |z.re - x| ≤ ε / 2 → 0 < z.im → z.im ≤ ε / 8 →
      c * z.im ≤ (F z).im := by
  have hopen : IsOpen (Metric.ball (x : ℂ) ε ∩ upperHalfPlaneSet) :=
    Metric.isOpen_ball.inter isOpen_upperHalfPlaneSet
  set k := 4 / ε with hk
  have hk0 : 0 < k := by positivity
  -- the centres of the discs which touch the real line near `x`
  let p : ℝ → ℂ := fun a ↦ a + (ε / 8 : ℝ) * Complex.I
  have hp (a : ℝ) (ha : a ∈ Icc (x - ε / 2) (x + ε / 2)) :
      p a ∈ Metric.ball (x : ℂ) ε ∩ upperHalfPlaneSet := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball_iff_norm, show p a - x = ((a - x : ℝ) : ℂ) + (ε / 8 : ℝ) * Complex.I by
        simp only [p]; push_cast; ring]
      refine (norm_add_le _ _).trans_lt ?_
      rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos (by positivity : 0 < ε / 8)]
      have : |a - x| ≤ ε / 2 := abs_le.2 ⟨by linarith [ha.1], by linarith [ha.2]⟩
      linarith
    · change 0 < (p a).im
      simp [p, hε]
  obtain ⟨a₀, ha₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.2 (by linarith : x - ε / 2 ≤ x + ε / 2))
    (f := fun a ↦ (F (p a)).im) (Complex.continuous_im.comp_continuousOn
      (hF.continuousOn.comp (by fun_prop) hp))
  set μ := (F (p a₀)).im with hμ
  have hμ0 : 0 < μ := hm (hp a₀ ha₀)
  refine ⟨min 1 (k * μ / 2), by positivity, min_le_left _ _, fun z hz hz0 hz1 ↦ ?_⟩
  -- the upper half-plane is mapped onto a disc which touches the real line at `Re z`
  let ψ : ℂ → ℂ := fun w ↦ z.re - 1 / (w + k * Complex.I)
  have hden {w : ℂ} (hw : 0 < w.im) : k < (w + k * Complex.I).im := by simp [hw]
  have hne {w : ℂ} (hw : 0 < w.im) : w + k * Complex.I ≠ 0 := fun h ↦ by
    have := hden hw
    rw [h] at this
    simp only [Complex.zero_im] at this
    linarith
  have hψ {w : ℂ} (hw : 0 < w.im) : ψ w ∈ Metric.ball (x : ℂ) ε ∩ upperHalfPlaneSet := by
    have h1 := hden hw
    refine ⟨?_, ?_⟩
    · rw [mem_ball_iff_norm, show ψ w - x = ((z.re - x : ℝ) : ℂ) - 1 / (w + k * Complex.I) by
        simp only [ψ]; push_cast; ring]
      refine (_root_.norm_sub_le _ _).trans_lt ?_
      rw [Complex.norm_real, Real.norm_eq_abs, norm_div, norm_one]
      have h2 : k ≤ ‖w + k * Complex.I‖ :=
        h1.le.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
      calc |z.re - x| + 1 / ‖w + k * Complex.I‖ ≤ ε / 2 + 1 / k := by gcongr
        _ = ε / 2 + ε / 4 := by rw [hk, one_div_div]
        _ < ε := by linarith
    · change 0 < (ψ w).im
      have h2 : (ψ w).im = (w + k * Complex.I).im / Complex.normSq (w + k * Complex.I) := by
        simp only [ψ, Complex.sub_im, Complex.ofReal_im, zero_sub, one_div, Complex.inv_im]
        ring
      rw [h2]
      exact div_pos (hk0.trans h1) (Complex.normSq_pos.2 (hne hw))
  have hd : DifferentiableOn ℂ (F ∘ ψ) upperHalfPlaneSet := by
    refine hF.comp (fun w hw ↦ ?_) fun w hw ↦ hψ hw
    have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ w + k * Complex.I) w := by fun_prop
    exact ((differentiableAt_const (z.re : ℂ)).sub ((differentiableAt_const (1 : ℂ)).div h1
      (hne hw))).differentiableWithinAt
  -- the two points of the upper half-plane which correspond to `z` and to the centre
  set τ := 1 / z.im - k with hτ
  have hτ1 : 1 / z.im ≤ 2 * τ := by
    have h1 : 2 * k ≤ 1 / z.im := by
      rw [le_div_iff₀ hz0, hk]
      calc 2 * (4 / ε) * z.im ≤ 2 * (4 / ε) * (ε / 8) := by gcongr
        _ = 1 := by field_simp; norm_num
    linarith
  have hτ0 : 0 < τ := by
    have : 0 < 1 / z.im := by positivity
    linarith
  have hψτ : ψ (τ * Complex.I) = z := by
    have h1 : (τ : ℂ) * Complex.I + k * Complex.I = (1 / z.im : ℝ) * Complex.I := by
      rw [← add_mul, hτ]; push_cast; ring
    simp only [ψ]
    rw [h1]
    have h2 : (z.im : ℂ) ≠ 0 := by exact_mod_cast hz0.ne'
    push_cast
    rw [show 1 / (1 / (z.im : ℂ) * Complex.I) = z.im / Complex.I by field_simp, Complex.div_I]
    conv_rhs => rw [← Complex.re_add_im z]
    ring
  have hψk : ψ (k * Complex.I) = p z.re := by
    simp only [ψ, p]
    have h2 : (k : ℂ) ≠ 0 := by exact_mod_cast hk0.ne'
    rw [show 1 / ((k : ℂ) * Complex.I + k * Complex.I) = (1 / (2 * k)) / Complex.I by
      field_simp; norm_num, Complex.div_I, hk]
    push_cast
    have h3 : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
    field_simp
    ring
  have key := schwarzPick_upperHalfPlane hd (fun w hw ↦ hm (hψ hw)) (z := τ * Complex.I)
    (w := k * Complex.I) (by simpa) (by simpa)
  simp only [Function.comp_apply, hψτ, hψk] at key
  set b := (F (p z.re)).im with hb
  have hbμ : μ ≤ b := hmin (show z.re ∈ Icc (x - ε / 2) (x + ε / 2) from
    ⟨by linarith [(abs_le.1 hz).1], by linarith [(abs_le.1 hz).2]⟩)
  have hFz : 0 < (F z).im := by
    rw [← hψτ]
    exact hm (hψ (by simpa))
  have h1 : b ≤ ‖F z - (starRingEnd ℂ) (F (p z.re))‖ := by
    refine le_trans ?_ ((le_abs_self _).trans (Complex.abs_im_le_norm _))
    simp only [Complex.sub_im, Complex.conj_im, sub_neg_eq_add]
    linarith
  have h2 : ‖(τ : ℂ) * Complex.I - (starRingEnd ℂ) (k * Complex.I)‖ = 1 / z.im := by
    have : (τ : ℂ) * Complex.I - (starRingEnd ℂ) (k * Complex.I) = (1 / z.im : ℝ) * Complex.I := by
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, hτ]
      push_cast
      ring
    rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg]
    positivity
  rw [h2] at key
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
    Complex.I_re, mul_zero, add_zero] at key
  have hb0 : 0 < b := hμ0.trans_le hbμ
  have h3 : τ * k * b ^ 2 ≤ (F z).im * b * (1 / z.im) ^ 2 := by
    refine le_trans ?_ key
    gcongr
  have h4 : τ * k * b ≤ (F z).im * (1 / z.im) ^ 2 := by
    refine le_of_mul_le_mul_right ?_ hb0
    linarith
  calc min 1 (k * μ / 2) * z.im ≤ k * μ / 2 * z.im := by gcongr; exact min_le_right _ _
    _ = 1 / z.im / 2 * k * μ * z.im ^ 2 := by field_simp
    _ ≤ τ * k * b * z.im ^ 2 := by gcongr; linarith
    _ ≤ (F z).im * (1 / z.im) ^ 2 * z.im ^ 2 := by gcongr
    _ = (F z).im := by field_simp

/-- By Cauchy's theorem for rectangles, a bound from below for the difference of `Im F` on two
horizontal lines gives a bound from below for the increment of `Re F` along a horizontal line
between them. -/
theorem exists_mul_le_re_sub {y₁ y₂ η₁ η₂ a b : ℝ} (hy : y₁ ≤ y₂) (hη : η₁ < η₂)
    (hF : DifferentiableOn ℂ F (Icc y₁ y₂ ×ℂ Icc η₁ η₂))
    (ha : ∀ y ∈ Icc y₁ y₂, a ≤ (F (y + η₂ * Complex.I)).im)
    (hb : ∀ y ∈ Icc y₁ y₂, (F (y + η₁ * Complex.I)).im ≤ b) :
    ∃ η ∈ Icc η₁ η₂, (a - b) * (y₂ - y₁) ≤
      (η₂ - η₁) * ((F (y₂ + η * Complex.I)).re - (F (y₁ + η * Complex.I)).re) := by
  have hmem {y η : ℝ} (hy : y ∈ Icc y₁ y₂) (hη : η ∈ Icc η₁ η₂) :
      (y : ℂ) + η * Complex.I ∈ Icc y₁ y₂ ×ℂ Icc η₁ η₂ := by
    simpa [Complex.mem_reProdIm] using ⟨hy, hη⟩
  have hh {η : ℝ} (hη : η ∈ Icc η₁ η₂) :
      ContinuousOn (fun y : ℝ ↦ F (y + η * Complex.I)) (Icc y₁ y₂) :=
    hF.continuousOn.comp (by fun_prop) fun y hy ↦ hmem hy hη
  have hv {y : ℝ} (hy : y ∈ Icc y₁ y₂) :
      ContinuousOn (fun η : ℝ ↦ F (y + η * Complex.I)) (Icc η₁ η₂) :=
    hF.continuousOn.comp (by fun_prop) fun η hη ↦ hmem hy hη
  have h₁ : η₁ ∈ Icc η₁ η₂ := ⟨le_rfl, hη.le⟩
  have h₂ : η₂ ∈ Icc η₁ η₂ := ⟨hη.le, le_rfl⟩
  have g₁ : y₁ ∈ Icc y₁ y₂ := ⟨le_rfl, hy⟩
  have g₂ : y₂ ∈ Icc y₁ y₂ := ⟨hy, le_rfl⟩
  have i₁ := (hh h₁).intervalIntegrable_of_Icc (μ := volume) hy
  have i₂ := (hh h₂).intervalIntegrable_of_Icc (μ := volume) hy
  have j₁ := (hv g₁).intervalIntegrable_of_Icc (μ := volume) hη.le
  have j₂ := (hv g₂).intervalIntegrable_of_Icc (μ := volume) hη.le
  have key := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F
    (y₁ + η₁ * Complex.I) (y₂ + η₂ * Complex.I)
    (by simpa [uIcc_of_le hy, uIcc_of_le hη.le] using hF)
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im,
    zero_add] at key
  have him := congrArg Complex.im key
  simp only [Complex.add_im, Complex.sub_im, smul_eq_mul, Complex.mul_im, Complex.I_re, zero_mul,
    Complex.I_im, one_mul, zero_add, Complex.zero_im] at him
  have e1 : (∫ y in y₁..y₂, F (y + η₁ * Complex.I)).im =
      ∫ y in y₁..y₂, (F (y + η₁ * Complex.I)).im :=
    (Complex.imCLM.intervalIntegral_comp_comm i₁).symm
  have e2 : (∫ y in y₁..y₂, F (y + η₂ * Complex.I)).im =
      ∫ y in y₁..y₂, (F (y + η₂ * Complex.I)).im :=
    (Complex.imCLM.intervalIntegral_comp_comm i₂).symm
  have e3 : (∫ η in η₁..η₂, F (y₁ + η * Complex.I)).re =
      ∫ η in η₁..η₂, (F (y₁ + η * Complex.I)).re :=
    (Complex.reCLM.intervalIntegral_comp_comm j₁).symm
  have e4 : (∫ η in η₁..η₂, F (y₂ + η * Complex.I)).re =
      ∫ η in η₁..η₂, (F (y₂ + η * Complex.I)).re :=
    (Complex.reCLM.intervalIntegral_comp_comm j₂).symm
  rw [e1, e2, e3, e4] at him
  have k₁ : ∫ y in y₁..y₂, (F (y + η₁ * Complex.I)).im ≤ b * (y₂ - y₁) := by
    refine (intervalIntegral.integral_mono_on hy ((Complex.continuous_im.comp_continuousOn
      (hh h₁)).intervalIntegrable_of_Icc hy)
      intervalIntegrable_const hb).trans_eq ?_
    simp [mul_comm]
  have k₂ : a * (y₂ - y₁) ≤ ∫ y in y₁..y₂, (F (y + η₂ * Complex.I)).im := by
    refine le_trans (le_of_eq ?_) (intervalIntegral.integral_mono_on hy intervalIntegrable_const
      ((Complex.continuous_im.comp_continuousOn (hh h₂)).intervalIntegrable_of_Icc hy) ha)
    simp [mul_comm]
  by_contra! hcon
  have k₃ : ∫ η in η₁..η₂, ((F (y₂ + η * Complex.I)).re - (F (y₁ + η * Complex.I)).re) <
      (a - b) * (y₂ - y₁) := by
    have hlt : ∀ η ∈ Icc η₁ η₂, (F (y₂ + η * Complex.I)).re - (F (y₁ + η * Complex.I)).re <
        (a - b) * (y₂ - y₁) / (η₂ - η₁) := fun η h ↦ by
      rw [lt_div_iff₀' (sub_pos.2 hη)]
      exact hcon η h
    have hc : ContinuousOn (fun η : ℝ ↦
        (F (y₂ + η * Complex.I)).re - (F (y₁ + η * Complex.I)).re) (Icc η₁ η₂) :=
      (Complex.continuous_re.comp_continuousOn (hv g₂)).sub
        (Complex.continuous_re.comp_continuousOn (hv g₁))
    refine (intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hη hc
      continuousOn_const (fun η h ↦ (hlt η ⟨h.1.le, h.2⟩).le) ⟨η₁, h₁, hlt η₁ h₁⟩).trans_eq ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    exact mul_div_cancel₀ _ (sub_pos.2 hη).ne'
  have l₁ : IntervalIntegrable (fun η : ℝ ↦ (F (y₁ + η * Complex.I)).re) volume η₁ η₂ :=
    (Complex.continuous_re.comp_continuousOn (hv g₁)).intervalIntegrable_of_Icc hη.le
  have l₂ : IntervalIntegrable (fun η : ℝ ↦ (F (y₂ + η * Complex.I)).re) volume η₁ η₂ :=
    (Complex.continuous_re.comp_continuousOn (hv g₂)).intervalIntegrable_of_Icc hη.le
  rw [intervalIntegral.integral_sub l₂ l₁] at k₃
  linarith

end HalfDisc

/-! ## Hull-closure membership of real points -/

/-- If the trajectory of `x` meets `U` up to time `t`, then every half-disc about `x` meets the
hull `K_t`. -/
theorem mem_closure_loewnerHull_of_not_exists (hU : Continuous U) (ht : 0 ≤ t) (hx : x ≠ U 0)
    (h : ¬ ∃ u, IsLoewnerTrajectory U t x u) : (x : ℂ) ∈ closure (loewnerHull U t) := by
  by_contra hcl
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl _ hcl
  -- the half-disc `D`
  have hD {z : ℂ} (hz : ‖z - x‖ < ε) (hz0 : 0 < z.im) : z ∈ loewnerDomain U t := by
    by_contra h1
    exact hball (mem_ball_iff_norm.2 hz) (subset_closure ⟨hz0, h1⟩)
  let u : ℂ → ℝ → ℂ := fun z s ↦ loewnerMap U s z
  have hu {z : ℂ} (hz : ‖z - x‖ < ε) (hz0 : 0 < z.im) : IsLoewnerTrajectory U t z (u z) :=
    isLoewnerTrajectory_loewnerMap hU ht (hD hz hz0)
  have hdiff (s : ℝ) (hs : s ∈ Icc 0 t) :
      DifferentiableOn ℂ (loewnerMap U s) (Metric.ball x ε ∩ upperHalfPlaneSet) := fun z hz ↦
    (hasDerivAt_loewnerMap hU hs.1 (loewnerDomain_anti hs.2
      (hD (mem_ball_iff_norm.1 hz.1) hz.2))).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc0, hc1, hc⟩ := exists_mul_im_le hε (hdiff t ⟨ht, le_rfl⟩) fun z hz ↦
    (bijOn_loewnerMap hU ht).mapsTo (hD (mem_ball_iff_norm.1 hz.1) hz.2)
  -- the points `y + i η` near `x`
  let q : ℝ → ℝ → ℂ := fun y η ↦ y + η * Complex.I
  have hqre (y η : ℝ) : (q y η).re = y := by simp [q]
  have hqim (y η : ℝ) : (q y η).im = η := by simp [q]
  have hqball {y η : ℝ} (hy : |y - x| ≤ ε / 2) (hη : 0 < η) (hη' : η ≤ ε / 8) :
      ‖q y η - x‖ < ε := by
    rw [show q y η - x = ((y - x : ℝ) : ℂ) + η * Complex.I by simp only [q]; push_cast; ring]
    refine (norm_add_le _ _).trans_lt ?_
    rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, Real.norm_eq_abs,
      Real.norm_of_nonneg hη.le]
    linarith
  have hqu {y η : ℝ} (hy : |y - x| ≤ ε / 2) (hη : 0 < η) (hη' : η ≤ ε / 8) :
      IsLoewnerTrajectory U t (q y η) (u (q y η)) :=
    hu (hqball hy hη hη') (by rwa [hqim])
  have hUc : Continuous fun r ↦ (U r : ℂ) := Complex.continuous_ofReal.comp hU
  have hcont {z : ℂ} {T : ℝ} {v : ℝ → ℂ} (hv : IsLoewnerTrajectory U T z v) :
      ContinuousOn (fun r ↦ 2 / ‖v r - U r‖ ^ 2) (Icc 0 T) :=
    continuousOn_const.div (((hv.continuousOn.sub hUc.continuousOn).norm).pow 2)
      fun r hr ↦ by simpa using hv.sub_ne_zero hr
  -- the integral of `2 / |g_s - U_s|²` is bounded
  set A := -Real.log c with hA
  have hA0 : 0 ≤ A := neg_nonneg.2 (Real.log_nonpos hc0.le hc1)
  have hint {y η : ℝ} (hy : |y - x| ≤ ε / 2) (hη : 0 < η) (hη' : η ≤ ε / 8) {a b : ℝ}
      (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ t) :
      ∫ r in a..b, 2 / ‖u (q y η) r - U r‖ ^ 2 ≤ A := by
    have h1 := hqu hy hη hη'
    have h2 := hc (q y η) (by rwa [hqre]) (by rwa [hqim]) (by rwa [hqim])
    change c * _ ≤ (u (q y η) t).im at h2
    rw [h1.im_eq hU ⟨ht, le_rfl⟩, hqim, mul_comm] at h2
    have h3 := Real.log_le_log hc0 (le_of_mul_le_mul_left h2 hη)
    rw [Real.log_exp] at h3
    refine (intervalIntegral.integral_mono_interval ha hab hb
      (Eventually.of_forall fun r ↦ by positivity) ?_).trans (by linarith)
    exact (hcont h1).intervalIntegrable_of_Icc ht
  -- so the maps `g_s` are Lipschitz
  have hlip {y y' η η' s : ℝ} (hy : |y - x| ≤ ε / 2) (hη : 0 < η) (hη' : η ≤ ε / 8)
      (hy' : |y' - x| ≤ ε / 2) (h0 : 0 < η') (h1 : η' ≤ ε / 8) (hs : s ∈ Icc 0 t) :
      ‖u (q y η) s - u (q y' η') s‖ ≤ ‖q y η - q y' η'‖ / c := by
    refine ((hqu hy hη hη').norm_sub_le (hqu hy' h0 h1) hU hs).trans ?_
    rw [div_eq_mul_inv _ c]
    gcongr
    have h2 := hint hy hη hη' le_rfl hs.1 hs.2
    have h3 := hint hy' h0 h1 le_rfl hs.1 hs.2
    calc _ ≤ Real.exp A := by gcongr; linarith
      _ = c⁻¹ := by rw [hA, Real.exp_neg, Real.exp_log hc0]
  -- the parameters
  set δ := ε / 4 with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨s₀, s₁, hs₀, hs₀₁, hs₁, v, hv, hvm⟩ := exists_forall_norm_sub_le_of_not_exists
    (m := min (c * δ / 16) (‖(x : ℂ) - U 0‖ / 2)) (z := x) hU ht
    (lt_min (by positivity) (half_pos (norm_pos_iff.2 (sub_ne_zero.2 (by exact_mod_cast hx)))))
    ((min_le_right _ _).trans_lt (half_lt_self
      (norm_pos_iff.2 (sub_ne_zero.2 (by exact_mod_cast hx))))) h
  set η₀ := min (ε / 8) (c ^ 2 * δ / 16) with hη₀
  have hη₀0 : 0 < η₀ := by positivity
  have hη₀1 : η₀ ≤ ε / 8 := min_le_left _ _
  have hη₀2 : η₀ / c ≤ c * δ / 16 := by
    rw [div_le_iff₀ hc0]
    exact (min_le_right _ _).trans_eq (by ring)
  have hx0 : |x - x| ≤ ε / 2 := by
    rw [sub_self, abs_zero]
    positivity
  -- near the end of its life, the trajectory of `x` is close to those of the points `x + i η`
  have hnear {η s : ℝ} (hη : 0 < η) (hη' : η ≤ η₀) (hs : s ∈ Icc 0 s₁) :
      ‖u (q x η) s - v s‖ ≤ η / c := by
    set I := ∫ r in (0 : ℝ)..s, 2 / ‖v r - U r‖ ^ 2 with hI
    have h1 : Tendsto (fun η' : ℝ ↦ (η - η') / c + η' * Real.exp ((A + I) / 2)) (𝓝[>] 0)
        (𝓝 (η / c)) := by
      have : Continuous fun η' : ℝ ↦ (η - η') / c + η' * Real.exp ((A + I) / 2) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto h1 ?_
    filter_upwards [Ioc_mem_nhdsGT hη] with η' hη'1
    have hst : s ∈ Icc 0 t := ⟨hs.1, hs.2.trans hs₁⟩
    have h2 := hlip (s := s) hx0 hη (hη'.trans hη₀1) hx0 hη'1.1
      (hη'1.2.trans (hη'.trans hη₀1)) hst
    have h3 : ‖q x η - q x η'‖ = η - η' := by
      rw [show q x η - q x η' = ((η - η' : ℝ) : ℂ) * Complex.I by simp only [q]; push_cast; ring,
        norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg]
      linarith [hη'1.2]
    have h4 := ((hqu hx0 hη'1.1 (hη'1.2.trans (hη'.trans hη₀1))).mono hs₁).norm_sub_le hv hU hs
    have h5 : ‖q x η' - x‖ = η' := by
      rw [show q x η' - x = (η' : ℂ) * Complex.I by simp only [q]; ring,
        norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hη'1.1.le]
    have h6 := hint hx0 hη'1.1 (hη'1.2.trans (hη'.trans hη₀1)) le_rfl hst.1 hst.2
    rw [h3] at h2
    rw [h5] at h4
    calc ‖u (q x η) s - v s‖ ≤ ‖u (q x η) s - u (q x η') s‖ + ‖u (q x η') s - v s‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (η - η') / c + η' * Real.exp ((A + I) / 2) := by
          refine add_le_add h2 (h4.trans ?_)
          have := hη'1.1.le
          gcongr
  -- the real part increases along horizontal lines
  have hinc {y y' η s : ℝ} (hy : x - ε / 2 ≤ y) (hyy' : y ≤ y') (hy' : y' ≤ x + ε / 2)
      (hη : 0 < η) (hη' : η ≤ η₀) (hs : s ∈ Icc 0 t) :
      c / 2 * (y' - y) - 2 * (η₀ / c) ≤ (u (q y' η) s).re - (u (q y η) s).re := by
    have habs {a : ℝ} (ha : a ∈ Icc y y') : |a - x| ≤ ε / 2 :=
      abs_le.2 ⟨by linarith [ha.1], by linarith [ha.2]⟩
    have h1 : c * η₀ / 2 < η₀ := by nlinarith
    have h1' : 0 < c * η₀ / 2 := by positivity
    have g1 : DifferentiableOn ℂ (loewnerMap U s) (Icc y y' ×ℂ Icc (c * η₀ / 2) η₀) := by
      refine (hdiff s hs).mono fun z hz ↦ ?_
      rw [Complex.mem_reProdIm] at hz
      have hz0 : 0 < z.im := h1'.trans_le hz.2.1
      have h3 := hqball (habs hz.1) hz0 (hz.2.2.trans hη₀1)
      rw [show q z.re z.im = z from Complex.re_add_im z] at h3
      exact ⟨mem_ball_iff_norm.2 h3, hz0⟩
    have g2 (a : ℝ) (ha : a ∈ Icc y y') : c * η₀ ≤ (loewnerMap U s (a + η₀ * Complex.I)).im := by
      have h3 := hc (q a η₀) (by rw [hqre]; exact habs ha) (by rwa [hqim]) (by rwa [hqim])
      rw [hqim] at h3
      exact h3.trans ((hqu (habs ha) hη₀0 hη₀1).im_le_im hU (by rwa [hqim]) hs)
    have g3 (a : ℝ) (ha : a ∈ Icc y y') :
        (loewnerMap U s (a + (c * η₀ / 2 : ℝ) * Complex.I)).im ≤ c * η₀ / 2 := by
      have h3 := (hqu (habs ha) h1' (h1.le.trans hη₀1)).mono hs.2
      have h4 := h3.im_le_im hU (by rwa [hqim]) ⟨le_rfl, hs.1⟩
      rw [h3.apply_zero, hqim] at h4
      exact h4
    obtain ⟨θ, hθ, h2⟩ := exists_mul_le_re_sub hyy' h1 g1 g2 g3
    have hθ0 : 0 < θ := h1'.trans_le hθ.1
    have h3 : c / 2 * (y' - y) ≤ (u (q y' θ) s).re - (u (q y θ) s).re := by
      change _ ≤ (η₀ - c * η₀ / 2) * ((u (q y' θ) s).re - (u (q y θ) s).re) at h2
      have h4 : 0 ≤ (u (q y' θ) s).re - (u (q y θ) s).re := by
        by_contra! h5
        have h6 : 0 ≤ (c * η₀ - c * η₀ / 2) * (y' - y) :=
          mul_nonneg (by linarith) (by linarith)
        nlinarith [mul_neg_of_pos_of_neg (sub_pos.2 h1) h5]
      have h5 : (c * η₀ - c * η₀ / 2) * (y' - y) ≤
          η₀ * ((u (q y' θ) s).re - (u (q y θ) s).re) :=
        h2.trans (by gcongr; linarith)
      refine le_of_mul_le_mul_left (le_trans (le_of_eq (by ring)) h5) hη₀0
    have h4 {a : ℝ} (ha : a ∈ Icc y y') :
        |(u (q a η) s).re - (u (q a θ) s).re| ≤ η₀ / c := by
      rw [← Complex.sub_re]
      refine (Complex.abs_re_le_norm _).trans ((hlip (habs ha) hη (hη'.trans hη₀1) (habs ha) hθ0
        (hθ.2.trans hη₀1) hs).trans ?_)
      gcongr
      rw [show q a η - q a θ = ((η - θ : ℝ) : ℂ) * Complex.I by
          simp only [q]; push_cast; ring,
        norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hθ.2]
    have h5 := (abs_le.1 (h4 (⟨hyy', le_rfl⟩ : y' ∈ Icc y y'))).1
    have h6 := (abs_le.1 (h4 (⟨le_rfl, hyy'⟩ : y ∈ Icc y y'))).2
    linarith
  -- a small height `η`
  obtain ⟨η, ⟨hη0, hηη₀⟩, hηδ, hηsmall⟩ :
      ∃ η ∈ Ioc 0 η₀, η ≤ δ ∧ 4 * δ * A * η < (s₁ - s₀) * c ^ 2 := by
    have h1 : Tendsto (fun η : ℝ ↦ 4 * δ * A * η) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun η : ℝ ↦ 4 * δ * A * η := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    have h2 : 0 < (s₁ - s₀) * c ^ 2 := mul_pos (sub_pos.2 hs₀₁) (by positivity)
    obtain ⟨η, h3, h4, h5⟩ := ((eventually_mem_set.2 (Ioc_mem_nhdsGT hη₀0)).and
      ((h1.eventually_lt_const h2).and (eventually_mem_set.2 (Ioc_mem_nhdsGT hδ0)))).exists
    exact ⟨η, h3, h5.2, h4⟩
  have hη1 := hηη₀.trans hη₀1
  have hyI {y : ℝ} (hy : y ∈ Icc (x - 2 * δ) (x + 2 * δ)) : |y - x| ≤ ε / 2 :=
    abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
  -- the integrand is continuous
  let f : ℝ × ℝ → ℂ := fun p ↦ u (q p.1 η) p.2 - U p.2
  have hqη (y y' : ℝ) : ‖q y η - q y' η‖ = |y - y'| := by
    rw [show q y η - q y' η = ((y - y' : ℝ) : ℂ) by simp only [q]; push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs]
  have hf : ContinuousOn f (Icc (x - 2 * δ) (x + 2 * δ) ×ˢ Icc 0 t) := by
    refine ContinuousOn.sub ?_ (hUc.comp continuous_snd).continuousOn
    refine continuousOn_prod_of_continuousOn_lipschitzOnWith (fun p : ℝ × ℝ ↦ u (q p.1 η) p.2)
      ⟨c⁻¹, by positivity⟩ (fun y hy ↦ (hqu (hyI hy) hη0 hη1).continuousOn) fun r hr ↦
        LipschitzOnWith.of_dist_le_mul fun y hy y' hy' ↦ ?_
    rw [dist_eq_norm]
    refine (hlip (hyI hy) hη0 hη1 (hyI hy') hη0 hη1 hr).trans_eq ?_
    rw [hqη, Real.dist_eq, div_eq_inv_mul]
    rfl
  have hf0 (p : ℝ × ℝ) (hp : p ∈ Icc (x - 2 * δ) (x + 2 * δ) ×ˢ Icc 0 t) : f p ≠ 0 :=
    (hqu (hyI hp.1) hη0 hη1).sub_ne_zero hp.2
  have hg : ContinuousOn (fun p ↦ 2 / ‖f p‖ ^ 2) (Icc (x - 2 * δ) (x + 2 * δ) ×ˢ Icc 0 t) :=
    continuousOn_const.div (hf.norm.pow 2) fun p hp ↦ by simpa using hf0 p hp
  have hδδ : x - 2 * δ ≤ x + 2 * δ := by linarith
  have hJ : Icc s₀ s₁ ⊆ Icc 0 t := Icc_subset_Icc hs₀ hs₁
  -- the mean over the segment is large at each time
  have hlow (r : ℝ) (hr : r ∈ Icc s₀ s₁) :
      c ^ 2 / η ≤ ∫ y in (x - 2 * δ)..(x + 2 * δ), 2 / ‖f (y, r)‖ ^ 2 := by
    have hrt := hJ hr
    have hrs : r ∈ Icc 0 s₁ := ⟨hs₀.trans hr.1, hr.2⟩
    have hfr : ContinuousOn (fun y ↦ f (y, r)) (Icc (x - 2 * δ) (x + 2 * δ)) :=
      hf.comp (by fun_prop) fun y hy ↦ ⟨hy, hrt⟩
    -- the real part of `g_r - U_r` changes sign
    have h1 : |(f (x, r)).re| ≤ c * δ / 8 := by
      refine (Complex.abs_re_le_norm _).trans ?_
      have h2 := norm_sub_le_norm_sub_add_norm_sub (u (q x η) r) (v r) (U r : ℂ)
      have h3 := hnear hη0 hηη₀ hrs
      have h4 := (hvm r hr).trans (min_le_left _ _)
      have h5 : η / c ≤ η₀ / c := by gcongr
      change ‖u (q x η) r - U r‖ ≤ _
      linarith
    have h2 := hinc (y := x) (y' := x + δ) (by linarith) (by linarith) (by linarith) hη0 hηη₀ hrt
    have h3 := hinc (y := x - δ) (y' := x) (by linarith) (by linarith) (by linarith) hη0 hηη₀ hrt
    have hre (y : ℝ) : (f (y, r)).re = (u (q y η) r).re - U r := by simp [f]
    rw [hre] at h1
    have hcδ : 0 < c * δ := by positivity
    have h4 : 0 ≤ (f (x + δ, r)).re := by
      rw [hre]
      linarith [(abs_le.1 h1).1]
    have h5 : (f (x - δ, r)).re ≤ 0 := by
      rw [hre]
      linarith [(abs_le.1 h1).2]
    obtain ⟨y₀, hy₀, hy₀0⟩ := intermediate_value_Icc (by linarith : x - δ ≤ x + δ)
      ((Complex.continuous_re.comp_continuousOn hfr).mono
        (Icc_subset_Icc (by linarith) (by linarith))) ⟨h5, h4⟩
    have hy₀I : y₀ ∈ Icc (x - 2 * δ) (x + 2 * δ) := ⟨by linarith [hy₀.1], by linarith [hy₀.2]⟩
    have h6 : ‖f (y₀, r)‖ ≤ η := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [show (f (y₀, r)).re = 0 from hy₀0, abs_zero, zero_add]
      have h7 := (hqu (hyI hy₀I) hη0 hη1).mono hrt.2
      have h8 := h7.im_le_im hU (by rwa [hqim]) ⟨le_rfl, hrt.1⟩
      rw [h7.apply_zero, hqim] at h8
      have h9 := h7.im_pos hU (by rwa [hqim]) ⟨hrt.1, le_rfl⟩
      have h10 : (f (y₀, r)).im = (u (q y₀ η) r).im := by simp [f]
      rwa [h10, abs_of_pos h9]
    have h7 {y : ℝ} (hy : y ∈ Icc (y₀ - η) (y₀ + η)) : ‖f (y, r)‖ ≤ 2 * η / c := by
      have hyI' : y ∈ Icc (x - 2 * δ) (x + 2 * δ) :=
        ⟨by linarith [hy₀.1, hy.1], by linarith [hy₀.2, hy.2]⟩
      have h8 := hlip (hyI hyI') hη0 hη1 (hyI hy₀I) hη0 hη1 hrt
      rw [hqη] at h8
      have h9 : |y - y₀| ≤ η := abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have h10 := norm_sub_le_norm_sub_add_norm_sub (u (q y η) r) (u (q y₀ η) r) (U r : ℂ)
      change ‖f (y, r)‖ ≤ _ + ‖f (y₀, r)‖ at h10
      have h11 : η ≤ η / c := by
        rw [le_div_iff₀ hc0]
        nlinarith
      have h12 : |y - y₀| / c ≤ η / c := by gcongr
      rw [show 2 * η / c = η / c + η / c by ring]
      linarith
    have h8 : ∫ y in (y₀ - η)..(y₀ + η), c ^ 2 / (2 * η ^ 2) = c ^ 2 / η := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      field_simp
      ring
    have hgr : ContinuousOn (fun y ↦ 2 / ‖f (y, r)‖ ^ 2) (Icc (x - 2 * δ) (x + 2 * δ)) :=
      hg.comp (f := fun y ↦ (y, r)) (by fun_prop) fun y hy ↦ ⟨hy, hrt⟩
    have h9 : Icc (y₀ - η) (y₀ + η) ⊆ Icc (x - 2 * δ) (x + 2 * δ) :=
      Icc_subset_Icc (by linarith [hy₀.1]) (by linarith [hy₀.2])
    rw [← h8]
    refine (intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      ((hgr.mono h9).intervalIntegrable_of_Icc (by linarith)) fun y hy ↦ ?_).trans
        (intervalIntegral.integral_mono_interval (by linarith [hy₀.1]) (by linarith)
          (by linarith [hy₀.2]) (Eventually.of_forall fun y ↦ by positivity)
          (hgr.intervalIntegrable_of_Icc hδδ))
    have h10 : 0 < ‖f (y, r)‖ := norm_pos_iff.2 (hf0 _ ⟨h9 hy, hrt⟩)
    calc c ^ 2 / (2 * η ^ 2) = 2 / (2 * η / c) ^ 2 := by field_simp
      _ ≤ 2 / ‖f (y, r)‖ ^ 2 := by gcongr; exact h7 hy
  -- the two bounds contradict each other
  have hon : IntegrableOn (Function.uncurry fun y r ↦ 2 / ‖f (y, r)‖ ^ 2)
      (uIoc (x - 2 * δ) (x + 2 * δ) ×ˢ uIoc s₀ s₁) := by
    rw [uIoc_of_le hδδ, uIoc_of_le hs₀₁.le]
    exact ((hg.mono (prod_mono_right hJ)).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
        (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hprod : Integrable (Function.uncurry fun y r ↦ 2 / ‖f (y, r)‖ ^ 2)
      ((volume.restrict (Ioc (x - 2 * δ) (x + 2 * δ))).prod (volume.restrict (Ioc s₀ s₁))) := by
    rw [uIoc_of_le hδδ, uIoc_of_le hs₀₁.le, IntegrableOn, Measure.volume_eq_prod,
      ← Measure.prod_restrict] at hon
    exact hon
  have hswap := intervalIntegral_intervalIntegral_swap hon
  have h1 : (s₁ - s₀) * (c ^ 2 / η) ≤
      ∫ r in s₀..s₁, ∫ y in (x - 2 * δ)..(x + 2 * δ), 2 / ‖f (y, r)‖ ^ 2 := by
    rw [← smul_eq_mul, ← intervalIntegral.integral_const]
    refine intervalIntegral.integral_mono_on hs₀₁.le intervalIntegrable_const ?_ hlow
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs₀₁.le]
    simp only [intervalIntegral.integral_of_le hδδ]
    exact hprod.integral_prod_right
  have h2 : ∫ y in (x - 2 * δ)..(x + 2 * δ), ∫ r in s₀..s₁, 2 / ‖f (y, r)‖ ^ 2 ≤
      4 * δ * A := by
    have h3 : ∫ _ in (x - 2 * δ)..(x + 2 * δ), A = 4 * δ * A := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [← h3]
    refine intervalIntegral.integral_mono_on hδδ ?_ intervalIntegrable_const fun y hy ↦
      hint (hyI hy) hη0 hη1 hs₀ hs₀₁.le hs₁
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hδδ]
    simp only [intervalIntegral.integral_of_le hs₀₁.le]
    exact hprod.integral_prod_left
  rw [hswap] at h2
  have h3 := h1.trans h2
  rw [mul_div_assoc', div_le_iff₀ hη0] at h3
  linarith

/-- **Hull-closure membership of real points.** A real point `x ≠ U_0` is in the closure of the hull `K_t` if
and only if the trajectory of `x` does not exist up to time `t`. -/
theorem mem_closure_loewnerHull_iff (hU : Continuous U) (ht : 0 ≤ t) (hx : x ≠ U 0) :
    (x : ℂ) ∈ closure (loewnerHull U t) ↔ ¬ ∃ u, IsLoewnerTrajectory U t x u := by
  refine ⟨?_, mem_closure_loewnerHull_of_not_exists hU ht hx⟩
  rintro hcl ⟨u, hu⟩
  obtain ⟨ε, hε, h⟩ := hu.exists_forall_norm_sub_lt hU ht
  obtain ⟨z, hz, hzx⟩ := Metric.mem_closure_iff.1 hcl ε hε
  exact hz.2 ⟨hz.1, h z (by rwa [dist_comm, dist_eq_norm] at hzx)⟩

end TruthMines.Core.Probability.StatMech
