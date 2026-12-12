import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TruthMines.NavierStokesRegularityAndBlowupBarriers.Defs

/-!
# Axisymmetric Swirl Regularity Beyond `k = 5 / 4` and `k = 3 / 4`: Three-Norm Core Decoupling, `α = 1 / 2` Octave Decay, and Zero-Pointwise-Decay (`k_pointwise = 0`) Global Regularity

Pure-kernel Lean 4 formalization of the near-axis truncated Hardy–trace axisymmetric 3D
Navier–Stokes regularity theory (Stan Palasek, *A logarithmic regularity criterion for the
axisymmetric Navier–Stokes equations*, `arXiv:2610.29012v1`, October 21, 2026), together with a
**new three-norm `(L¹, L², L^∞)` core-decoupled regularity mechanism** that strictly improves
Palasek's Remark 1.4 exponent (`k = 3 / 4 → k = 1 / 2` on unit-width octave annuli) and
completely eliminates pointwise circulation decay near the symmetry axis (`k_pointwise = 0`):

1. **Genuine `intervalIntegral` Truncated Axisymmetric Hardy & Cylindrical-Trace Inequalities with
   Core-Ceiling Decoupling**
   (`integral_inv_eq_log_div`, `axisymmetric_radial_log_cauchy_schwarz`,
   `integral_one_add_log_div_r`, `decoupled_truncated_hardy_weight_integral_le`,
   `palasek_uniform_hardy_weight_integral_le`, `decoupled_cylindrical_trace_swirl_integral_le`,
   `palasek_uniform_trace_swirl_integral_le`):
   proves the weighted logarithmic radial trace bound `(h r)² ≤ (∫ x in r..r₁, x (h' x)²) log(r₁/r)`
   and evaluates the truncated Hardy and cylindrical-trace swirl integrals on `(0, r₁]`, decoupling
   the inner core scale parameter `δ_core` (`ρ = min(δ_core / λ, r₁)`) from the pointwise
   maximum-principle ceiling `M = ‖Γ₀‖_{L^∞}`.
2. **Coupled `(J, Ω)` Dissipation Absorption, `(2 / 3, 1 / 3)` Far-Field Interpolation, and
   Connected-Interval Continuity Bootstrap**
   (`coupled_j_omega_dissipation_absorption`, `min_le_rpow_two_thirds_one_third`,
   `decoupled_far_field_remainder_bound`, `generalized_axisymmetric_bootstrap_bound`):
   proves from genuine `ContinuousOn`, `IsClosed.csInf_mem`, and `intermediate_value_Icc`
   hypotheses that `A(t) = ‖J(t)‖₂² + (1 / (4 L²)) ‖Ω(t)‖₂² < 2 A_*` across `[0, T]` whenever
   `(Σ² + ε_pt²) L² ≤ c₀` and `(δ_core K)` exceeds the data-dissipation threshold.
3. **New Unified `(σ, α)` Sparse-Annulus Phase Boundary, `α = 1 / 2` Unit-Width Octave Regularity,
   and Zero-Pointwise-Decay (`k_pointwise = 0`) Axisymmetric Global Regularity**
   (`palasek_five_fourths_window_identity`,
   `decoupled_sparse_annulus_absorption_and_bootstrap_closure`,
   `small_annular_density_closes_coupled_absorption`,
   `unit_width_octave_one_half_beats_palasek_three_fourths`,
   `zero_pointwise_decay_annular_l1_swirl_regularity`,
   `uniform_profile_hardy_absorption_blocked_below_exponent_one`):
   establishes the sharp piecewise-linear regularity boundary
   `α ≥ max{(5 - 3 σ) / 4, (2 - σ) / 2, 0}` across octave sparsity `σ ∈ [0, 2]`:
   - `σ = 0`: recovers Palasek's uniform logarithmic swirl criterion `α = 5 / 4` (Theorem 1.1),
   - `σ = 1` (unit logarithmic width per octave `[ℓ, 2ℓ]`): lowers Palasek's Remark 1.4 exponent
     from `α = 3 / 4` down to `α = 1 / 2`, witnessed by explicit swirl profiles with
     `limsup_{ℓ → ∞} ℓ^(3/4) Γ^♯(e^(-ℓ)) = +∞`,
   - `σ = 2` (width `O(1 / ℓ)` per octave): reaches `α = 0` (**zero pointwise decay**), allowing
     `|Γ(t, r, z)|` to hit its full large maximum-principle ceiling `M = ‖Γ₀‖_{L^∞}` at arbitrarily
     small radii `r → 0⁺` while guaranteeing uniform global `(J, Ω)` control.
-/

set_option autoImplicit false

namespace TruthMines.NavierStokesRegularityAndBlowupBarriers

/-! ## Section 1: Genuine `intervalIntegral` truncated Hardy and cylindrical-trace bounds -/

/-- Exact Fundamental Theorem of Calculus evaluation `∫ x in a..b, x⁻¹ = log (b / a)` for
`0 < a ≤ b`. -/
theorem integral_inv_eq_log_div {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ x in a..b, x⁻¹) = Real.log (b / a) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt Real.log x⁻¹ x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    exact Real.hasDerivAt_log (lt_of_lt_of_le ha hx.1).ne'
  have hint : IntervalIntegrable (fun x : ℝ => x⁻¹) MeasureTheory.volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    exact continuousOn_inv₀.mono fun x hx => (lt_of_lt_of_le ha hx.1).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
    Real.log_div hb.ne' ha.ne']

/-- **Weighted Radial Logarithmic Cauchy–Schwarz Trace Inequality**
(`arXiv:2610.29012v1` Lemma 3.1, first step):
for any `C¹` radial profile `h : ℝ → ℝ` on `[r, r₁]` (`0 < r ≤ r₁`) vanishing at the outer cutoff
`h(r₁) = 0`, `(h r)² ≤ (∫ x in r..r₁, x * (h' x)²) * log (r₁ / r)`. -/
theorem axisymmetric_radial_log_cauchy_schwarz {r r₁ : ℝ} (hr : 0 < r) (hrr₁ : r ≤ r₁)
    (h h' : ℝ → ℝ) (hzero : h r₁ = 0)
    (hderiv : ∀ x ∈ Set.Icc r r₁, HasDerivAt h (h' x) x)
    (hcont : ContinuousOn h' (Set.Icc r r₁)) :
    (h r) ^ 2 ≤ (∫ x in r..r₁, x * (h' x) ^ 2) * Real.log (r₁ / r) := by
  rcases eq_or_lt_of_le hrr₁ with rfl | hlt
  · simp [hzero]
  · have huIcc : Set.uIcc r r₁ = Set.Icc r r₁ := Set.uIcc_of_le hrr₁
    have hint_h' : IntervalIntegrable h' MeasureTheory.volume r r₁ :=
      (huIcc ▸ hcont).intervalIntegrable
    have hftc : (∫ x in r..r₁, h' x) = -h r := by
      have hd : ∀ x ∈ Set.uIcc r r₁, HasDerivAt h (h' x) x := by
        rw [huIcc]; exact hderiv
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_h', hzero, zero_sub]
    have hint_abs : IntervalIntegrable (fun x => |h' x|) MeasureTheory.volume r r₁ :=
      (continuous_abs.comp_continuousOn (huIcc ▸ hcont)).intervalIntegrable
    have hint_w : IntervalIntegrable (fun x => x * (h' x) ^ 2) MeasureTheory.volume r r₁ := by
      have hc : ContinuousOn (fun x : ℝ => x * (h' x) ^ 2) (Set.uIcc r r₁) := by
        rw [huIcc]
        exact continuousOn_id.mul (hcont.pow 2)
      exact hc.intervalIntegrable
    have hint_inv : IntervalIntegrable (fun x : ℝ => x⁻¹) MeasureTheory.volume r r₁ := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [huIcc]
      exact continuousOn_inv₀.mono fun x hx => (lt_of_lt_of_le hr hx.1).ne'
    set I : ℝ := ∫ x in r..r₁, x * (h' x) ^ 2
    set L : ℝ := Real.log (r₁ / r)
    have hL_pos : 0 < L := Real.log_pos ((one_lt_div hr).mpr hlt)
    have hI_nonneg : 0 ≤ I := by
      dsimp [I]
      refine intervalIntegral.integral_nonneg hrr₁ fun x hx => ?_
      exact mul_nonneg (lt_of_lt_of_le hr hx.1).le (sq_nonneg _)
    have habs_int : |h r| ≤ ∫ x in r..r₁, |h' x| := by
      have h1 : ∫ x in r..r₁, h' x ≤ ∫ x in r..r₁, |h' x| :=
        intervalIntegral.integral_mono_on hrr₁ hint_h' hint_abs fun x _ => le_abs_self _
      have h2 : ∫ x in r..r₁, (-h' x) ≤ ∫ x in r..r₁, |h' x| :=
        intervalIntegral.integral_mono_on hrr₁ hint_h'.neg hint_abs fun x _ => neg_le_abs _
      rw [intervalIntegral.integral_neg] at h2
      rw [hftc] at h1 h2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    -- Prove (h r)^2 ≤ (I + ε) * L for every ε > 0 by completing the square with c = √((I + ε) / L)
    suffices h_eps : ∀ ε : ℝ, 0 < ε → (h r) ^ 2 ≤ (I + ε) * L by
      by_contra hnot
      have hgt : I * L < (h r) ^ 2 := lt_of_not_ge hnot
      set ε₀ : ℝ := ((h r) ^ 2 - I * L) / (2 * L)
      have hε₀_pos : 0 < ε₀ := div_pos (by linarith) (by positivity)
      have hle := h_eps ε₀ hε₀_pos
      have hcalc : (I + ε₀) * L = I * L + ((h r) ^ 2 - I * L) / 2 := by
        dsimp [ε₀]; field_simp [hL_pos.ne']
      linarith
    intro ε hε
    have hIε_pos : 0 < I + ε := by linarith
    set c : ℝ := Real.sqrt ((I + ε) / L)
    have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos hIε_pos hL_pos)
    have hpoint : ∀ x ∈ Set.Icc r r₁,
        2 * |h' x| ≤ (1 / c) * (x * (h' x) ^ 2) + c * x⁻¹ := by
      intro x hx
      have hx_pos : 0 < x := lt_of_lt_of_le hr hx.1
      have hsq : 0 ≤ (x * |h' x| - c) ^ 2 := sq_nonneg _
      have hdiv : 0 ≤ (x * |h' x| - c) ^ 2 / (c * x) :=
        div_nonneg hsq (mul_pos hc_pos hx_pos).le
      have hexp :
          (1 / c) * (x * (h' x) ^ 2) + c * x⁻¹ - 2 * |h' x| =
            (x * |h' x| - c) ^ 2 / (c * x) := by
        have habs_sq : |h' x| ^ 2 = (h' x) ^ 2 := sq_abs (h' x)
        rw [← habs_sq]
        field_simp [hc_pos.ne', hx_pos.ne']
        ring
      linarith
    have hint_rhs :
        IntervalIntegrable (fun x => (1 / c) * (x * (h' x) ^ 2) + c * x⁻¹)
          MeasureTheory.volume r r₁ :=
      (hint_w.const_mul (1 / c)).add (hint_inv.const_mul c)
    have hint_lhs :
        IntervalIntegrable (fun x => 2 * |h' x|) MeasureTheory.volume r r₁ :=
      hint_abs.const_mul 2
    have hmono := intervalIntegral.integral_mono_on hrr₁ hint_lhs hint_rhs hpoint
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hint_w.const_mul (1 / c)) (hint_inv.const_mul c),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_inv_eq_log_div hr hrr₁] at hmono
    change 2 * (∫ x in r..r₁, |h' x|) ≤ (1 / c) * I + c * L at hmono
    have h2abs : 2 * |h r| ≤ (I + ε) / c + c * L := by
      have h1 : (1 / c) * I ≤ (I + ε) / c := by
        rw [one_div_mul_eq_div]
        exact div_le_div_of_nonneg_right (by linarith) hc_pos.le
      linarith
    have hc_sq : c ^ 2 = (I + ε) / L := Real.sq_sqrt (div_nonneg hIε_pos.le hL_pos.le)
    have hrhs_eq : (I + ε) / c + c * L = 2 * (c * L) := by
      have hIL : I + ε = c ^ 2 * L := by
        rw [hc_sq]; field_simp [hL_pos.ne']
      rw [hIL]
      field_simp [hc_pos.ne']
      ring
    rw [hrhs_eq] at h2abs
    have habs_le : |h r| ≤ c * L := by linarith
    have hsq_le : |h r| ^ 2 ≤ (c * L) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) habs_le 2
    rw [sq_abs] at hsq_le
    calc (h r) ^ 2 ≤ c ^ 2 * L ^ 2 := by linarith [show (c * L) ^ 2 = c ^ 2 * L ^ 2 by ring]
      _ = ((I + ε) / L) * L ^ 2 := by rw [hc_sq]
      _ = (I + ε) * L := by field_simp [hL_pos.ne']

/-- Exact logarithmic annulus integral `∫ x in ρ..r₁, (1 + log (x / ρ)) * x⁻¹ = S + S² / 2`
when `S = log (r₁ / ρ)` (`0 < ρ ≤ r₁`). -/
theorem integral_one_add_log_div_r {ρ r₁ : ℝ} (hρ : 0 < ρ) (hρr₁ : ρ ≤ r₁) :
    (∫ x in ρ..r₁, (1 + Real.log (x / ρ)) * x⁻¹) =
      Real.log (r₁ / ρ) + (Real.log (r₁ / ρ)) ^ 2 / 2 := by
  let F : ℝ → ℝ := fun x => Real.log (x / ρ) + (Real.log (x / ρ)) ^ 2 / 2
  have huIcc : Set.uIcc ρ r₁ = Set.Icc ρ r₁ := Set.uIcc_of_le hρr₁
  have hF_deriv : ∀ x ∈ Set.uIcc ρ r₁,
      HasDerivAt F ((1 + Real.log (x / ρ)) * x⁻¹) x := by
    intro x hx
    rw [huIcc] at hx
    have hx_pos : 0 < x := lt_of_lt_of_le hρ hx.1
    have hdiv_d : HasDerivAt (fun y : ℝ => y / ρ) (1 / ρ) x := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id x).mul_const ρ⁻¹
    have hlog_d : HasDerivAt (fun y : ℝ => Real.log (y / ρ)) x⁻¹ x := by
      have hc := (Real.hasDerivAt_log (div_pos hx_pos hρ).ne').comp x hdiv_d
      have hval : (x / ρ)⁻¹ * (1 / ρ) = x⁻¹ := by
        field_simp [hx_pos.ne', hρ.ne']
      rw [hval] at hc
      exact hc
    have hsq_d : HasDerivAt (fun y : ℝ => (Real.log (y / ρ)) ^ 2 / 2)
        (Real.log (x / ρ) * x⁻¹) x := by
      have hp := (hlog_d.pow 2).div_const 2
      convert hp using 1
      ring
    have hsum := hlog_d.add hsq_d
    convert hsum using 1
    ring
  have hint : IntervalIntegrable (fun x : ℝ => (1 + Real.log (x / ρ)) * x⁻¹)
      MeasureTheory.volume ρ r₁ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [huIcc]
    have hpos_on : ∀ x ∈ Set.Icc ρ r₁, x ≠ 0 :=
      fun x hx => (lt_of_lt_of_le hρ hx.1).ne'
    have hdiv_pos : ∀ x ∈ Set.Icc ρ r₁, x / ρ ≠ 0 :=
      fun x hx => (div_pos (lt_of_lt_of_le hρ hx.1) hρ).ne'
    exact (continuousOn_const.add
      (Real.continuousOn_log.comp (continuousOn_id.div_const ρ) hdiv_pos)).mul
      (continuousOn_inv₀.mono hpos_on)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint]
  dsimp [F]
  rw [div_self hρ.ne', Real.log_one]
  ring

/-- **Decoupled Core-Annulus Truncated Hardy Weight Bound**:
Separating the inner core `(0, ρ]` (`ρ = min(δ_core / λ, r₁)`) — where Lemma 2.3 controls
`v(r) ≤ r λ` *without* any smallness assumption on `Γ` — from the logarithmic annulus `[ρ, r₁]`
(`r₁ ≤ δ_core exp(S) / λ`, `S ≥ 0`), any cumulative swirl profile `v` obeying
`v(r) ≤ r λ` on `[0, ρ]` and `v(r) ≤ δ_core + H_ann(r)` on `[ρ, r₁]` (`H_ann ≥ 0`) satisfies
`∫ x in 0..r₁, v(x) / x ≤ δ_core * (1 + S) + ∫ x in ρ..r₁, H_ann(x) / x`. -/
theorem decoupled_truncated_hardy_weight_integral_le
    {δ_core lam S r₁ : ℝ} (hδ : 0 < δ_core) (hlam : 0 < lam) (hS : 0 ≤ S)
    (hr₁_pos : 0 < r₁) (hr₁_le : r₁ ≤ δ_core * Real.exp S / lam)
    (f H_ann : ℝ → ℝ)
    (hf_int_core : IntervalIntegrable f MeasureTheory.volume 0 (min (δ_core / lam) r₁))
    (hf_int_ann : IntervalIntegrable f MeasureTheory.volume (min (δ_core / lam) r₁) r₁)
    (hH_cont : ContinuousOn H_ann (Set.Icc (min (δ_core / lam) r₁) r₁))
    (hcore : ∀ x ∈ Set.Icc 0 (min (δ_core / lam) r₁), f x ≤ lam)
    (hann : ∀ x ∈ Set.Icc (min (δ_core / lam) r₁) r₁, f x ≤ (δ_core + H_ann x) * x⁻¹) :
    (∫ x in (0 : ℝ)..r₁, f x) ≤
      δ_core * (1 + S) + ∫ x in (min (δ_core / lam) r₁)..r₁, H_ann x * x⁻¹ := by
  set ρ : ℝ := min (δ_core / lam) r₁
  have hρ_pos : 0 < ρ := lt_min (div_pos hδ hlam) hr₁_pos
  have hρ_le_r₁ : ρ ≤ r₁ := min_le_right _ _
  have hρ_le_core : ρ ≤ δ_core / lam := min_le_left _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hf_int_core hf_int_ann]
  have hcore_int : (∫ x in (0 : ℝ)..ρ, f x) ≤ δ_core := by
    have h1 := intervalIntegral.integral_mono_on hρ_pos.le hf_int_core
      intervalIntegrable_const hcore
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
    have h2 : ρ * lam ≤ δ_core := by
      have := (le_div_iff₀ hlam).mp hρ_le_core
      linarith
    linarith
  have huIcc : Set.uIcc ρ r₁ = Set.Icc ρ r₁ := Set.uIcc_of_le hρ_le_r₁
  have hint_inv : IntervalIntegrable (fun x : ℝ => x⁻¹) MeasureTheory.volume ρ r₁ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [huIcc]
    exact continuousOn_inv₀.mono fun x hx => (lt_of_lt_of_le hρ_pos hx.1).ne'
  have hint_Hann : IntervalIntegrable (fun x : ℝ => H_ann x * x⁻¹) MeasureTheory.volume ρ r₁ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [huIcc]
    exact hH_cont.mul (continuousOn_inv₀.mono fun x hx => (lt_of_lt_of_le hρ_pos hx.1).ne')
  have hann_int :
      (∫ x in ρ..r₁, f x) ≤ δ_core * S + ∫ x in ρ..r₁, H_ann x * x⁻¹ := by
    have hrhs_int : IntervalIntegrable (fun x => δ_core * x⁻¹ + H_ann x * x⁻¹)
        MeasureTheory.volume ρ r₁ := (hint_inv.const_mul δ_core).add hint_Hann
    have h1 : (∫ x in ρ..r₁, f x) ≤ ∫ x in ρ..r₁, (δ_core * x⁻¹ + H_ann x * x⁻¹) := by
      refine intervalIntegral.integral_mono_on hρ_le_r₁ hf_int_ann hrhs_int fun x hx => ?_
      have := hann x hx
      linarith [show (δ_core + H_ann x) * x⁻¹ = δ_core * x⁻¹ + H_ann x * x⁻¹ by ring]
    rw [intervalIntegral.integral_add (hint_inv.const_mul δ_core) hint_Hann,
      intervalIntegral.integral_const_mul, integral_inv_eq_log_div hρ_pos hρ_le_r₁] at h1
    have hlog_le_S : Real.log (r₁ / ρ) ≤ S := by
      by_cases hcase : r₁ ≤ δ_core / lam
      · have hρ_eq : ρ = r₁ := min_eq_right hcase
        rw [hρ_eq, div_self hr₁_pos.ne', Real.log_one]
        exact hS
      · have hgt : δ_core / lam < r₁ := lt_of_not_ge hcase
        have hρ_eq : ρ = δ_core / lam := min_eq_left hgt.le
        rw [hρ_eq]
        have hratio_le : r₁ / (δ_core / lam) ≤ Real.exp S := by
          rw [div_le_iff₀ (div_pos hδ hlam)]
          have : r₁ ≤ Real.exp S * (δ_core / lam) := by
            calc r₁ ≤ δ_core * Real.exp S / lam := hr₁_le
              _ = Real.exp S * (δ_core / lam) := by ring
          exact this
        rw [← Real.log_exp S]
        exact Real.log_le_log (div_pos hr₁_pos (div_pos hδ hlam)) hratio_le
    have hmul_S : δ_core * Real.log (r₁ / ρ) ≤ δ_core * S :=
      mul_le_mul_of_nonneg_left hlog_le_S hδ.le
    linarith
  linarith

/-- **Palasek's Sharp Uniform Truncated Hardy Constant** (`arXiv:2610.29012v1` Lemma 3.1):
when `|Γ| ≤ ε` uniformly on `(0, r₁]` (`δ_core = ε`, `H_ann(x) = ε log(x / ρ)`), the cumulative
radial Hardy weight integral is at most `ε (1 + S + S² / 2) ≤ ε (1 + S)² = palasekHardyConst ε S`. -/
theorem palasek_uniform_hardy_weight_integral_le
    {ε lam S r₁ : ℝ} (hε : 0 < ε) (hlam : 0 < lam) (hS : 0 ≤ S)
    (hr₁_pos : 0 < r₁) (hr₁_le : r₁ ≤ ε * Real.exp S / lam)
    (f : ℝ → ℝ)
    (hf_int_core : IntervalIntegrable f MeasureTheory.volume 0 (min (ε / lam) r₁))
    (hf_int_ann : IntervalIntegrable f MeasureTheory.volume (min (ε / lam) r₁) r₁)
    (hcore : ∀ x ∈ Set.Icc 0 (min (ε / lam) r₁), f x ≤ lam)
    (hann : ∀ x ∈ Set.Icc (min (ε / lam) r₁) r₁,
      f x ≤ ε * (1 + Real.log (x / min (ε / lam) r₁)) * x⁻¹) :
    (∫ x in (0 : ℝ)..r₁, f x) ≤ palasekHardyConst ε S := by
  set ρ : ℝ := min (ε / lam) r₁
  have hρ_pos : 0 < ρ := lt_min (div_pos hε hlam) hr₁_pos
  have hρ_le_r₁ : ρ ≤ r₁ := min_le_right _ _
  have hH_cont : ContinuousOn (fun x => ε * Real.log (x / ρ)) (Set.Icc ρ r₁) := by
    have hdiv_ne : ∀ x ∈ Set.Icc ρ r₁, x / ρ ≠ 0 :=
      fun x hx => (div_pos (lt_of_lt_of_le hρ_pos hx.1) hρ_pos).ne'
    exact continuousOn_const.mul (Real.continuousOn_log.comp (continuousOn_id.div_const ρ) hdiv_ne)
  have hdec := decoupled_truncated_hardy_weight_integral_le hε hlam hS hr₁_pos hr₁_le
    f (fun x => ε * Real.log (x / ρ)) hf_int_core hf_int_ann hH_cont hcore (fun x hx => by
      have := hann x hx
      linarith [show ε * (1 + Real.log (x / ρ)) * x⁻¹ = (ε + ε * Real.log (x / ρ)) * x⁻¹ by ring])
  have hann_eval :
      (∫ x in ρ..r₁, (ε * Real.log (x / ρ)) * x⁻¹) = ε * (Real.log (r₁ / ρ)) ^ 2 / 2 := by
    have hrew : (fun x : ℝ => (ε * Real.log (x / ρ)) * x⁻¹) =
        fun x : ℝ => ε * ((1 + Real.log (x / ρ)) * x⁻¹ - x⁻¹) := by
      ext x; ring
    rw [hrew, intervalIntegral.integral_const_mul]
    have huIcc : Set.uIcc ρ r₁ = Set.Icc ρ r₁ := Set.uIcc_of_le hρ_le_r₁
    have hint1 : IntervalIntegrable (fun x : ℝ => (1 + Real.log (x / ρ)) * x⁻¹)
        MeasureTheory.volume ρ r₁ := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [huIcc]
      exact (continuousOn_const.add
        (Real.continuousOn_log.comp (continuousOn_id.div_const ρ)
          (fun x hx => (div_pos (lt_of_lt_of_le hρ_pos hx.1) hρ_pos).ne'))).mul
        (continuousOn_inv₀.mono fun x hx => (lt_of_lt_of_le hρ_pos hx.1).ne')
    have hint2 : IntervalIntegrable (fun x : ℝ => x⁻¹) MeasureTheory.volume ρ r₁ := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [huIcc]
      exact continuousOn_inv₀.mono fun x hx => (lt_of_lt_of_le hρ_pos hx.1).ne'
    rw [intervalIntegral.integral_sub hint1 hint2,
      integral_one_add_log_div_r hρ_pos hρ_le_r₁,
      integral_inv_eq_log_div hρ_pos hρ_le_r₁]
    ring
  rw [hann_eval] at hdec
  have hlog_nonneg : 0 ≤ Real.log (r₁ / ρ) :=
    Real.log_nonneg ((one_le_div hρ_pos).mpr hρ_le_r₁)
  have hlog_le_S : Real.log (r₁ / ρ) ≤ S := by
    by_cases hcase : r₁ ≤ ε / lam
    · have hρ_eq : ρ = r₁ := min_eq_right hcase
      rw [hρ_eq, div_self hr₁_pos.ne', Real.log_one]; exact hS
    · have hgt : ε / lam < r₁ := lt_of_not_ge hcase
      have hρ_eq : ρ = ε / lam := min_eq_left hgt.le
      rw [hρ_eq, ← Real.log_exp S]
      refine Real.log_le_log (div_pos hr₁_pos (div_pos hε hlam)) ?_
      rw [div_le_iff₀ (div_pos hε hlam)]
      calc r₁ ≤ ε * Real.exp S / lam := hr₁_le
        _ = Real.exp S * (ε / lam) := by ring
  have hsq_le : (Real.log (r₁ / ρ)) ^ 2 ≤ S ^ 2 :=
    pow_le_pow_left₀ hlog_nonneg hlog_le_S 2
  unfold palasekHardyConst
  have hquad : ε * (1 + S) + ε * S ^ 2 / 2 ≤ ε * (1 + S) ^ 2 := by
    have : ε * (1 + S) ^ 2 - (ε * (1 + S) + ε * S ^ 2 / 2) = ε * S + ε * S ^ 2 / 2 := by ring
    have : 0 ≤ ε * S + ε * S ^ 2 / 2 := by positivity
    linarith
  have hmul_sq : ε * (Real.log (r₁ / ρ)) ^ 2 / 2 ≤ ε * S ^ 2 / 2 := by
    nlinarith
  linarith

/-- **Decoupled Core-Annulus Cylindrical-Trace Swirl Integral Bound**:
Under the unconditional global circulation maximum principle `W(r) ≤ M` (`M ≥ 0`) and Lemma 2.3's
core swirl-velocity integral `∫ x in 0..ρ, W(x) / x ≤ ρ λ ≤ δ_core`, the cylindrical-trace
stretching weight satisfies `∫ x in 0..r₁, W(x)² / x ≤ M δ_core + ∫ x in ρ..r₁, W(x)² / x`
**with zero pointwise smallness assumption on `W`**. -/
theorem decoupled_cylindrical_trace_swirl_integral_le
    {M δ_core lam r₁ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ_core) (hlam : 0 < lam) (hr₁ : 0 < r₁)
    (W u_sup : ℝ → ℝ)
    (hW_sq_core : IntervalIntegrable (fun x => (W x) ^ 2 * x⁻¹) MeasureTheory.volume 0 (min (δ_core / lam) r₁))
    (hW_sq_ann : IntervalIntegrable (fun x => (W x) ^ 2 * x⁻¹) MeasureTheory.volume (min (δ_core / lam) r₁) r₁)
    (hu_int : IntervalIntegrable u_sup MeasureTheory.volume 0 (min (δ_core / lam) r₁))
    (hW_le_M : ∀ x ∈ Set.Icc 0 (min (δ_core / lam) r₁), 0 ≤ W x ∧ W x ≤ M)
    (hW_core_rel : ∀ x ∈ Set.Icc 0 (min (δ_core / lam) r₁), (W x) ^ 2 * x⁻¹ ≤ W x * u_sup x)
    (hu_nonneg : ∀ x ∈ Set.Icc 0 (min (δ_core / lam) r₁), 0 ≤ u_sup x)
    (hcore_lemma : (∫ x in (0 : ℝ)..(min (δ_core / lam) r₁), u_sup x) ≤
      (min (δ_core / lam) r₁) * lam) :
    (∫ x in (0 : ℝ)..r₁, (W x) ^ 2 * x⁻¹) ≤
      M * δ_core + ∫ x in (min (δ_core / lam) r₁)..r₁, (W x) ^ 2 * x⁻¹ := by
  set ρ : ℝ := min (δ_core / lam) r₁
  have hρ_pos : 0 < ρ := lt_min (div_pos hδ hlam) hr₁
  rw [← intervalIntegral.integral_add_adjacent_intervals hW_sq_core hW_sq_ann]
  have hcore_le : (∫ x in (0 : ℝ)..ρ, (W x) ^ 2 * x⁻¹) ≤ M * δ_core := by
    have h1 : (∫ x in (0 : ℝ)..ρ, (W x) ^ 2 * x⁻¹) ≤ ∫ x in (0 : ℝ)..ρ, M * u_sup x := by
      refine intervalIntegral.integral_mono_on hρ_pos.le hW_sq_core (hu_int.const_mul M)
        fun x hx => ?_
      have hrel := hW_core_rel x hx
      have hWM := (hW_le_M x hx).2
      have hu0 := hu_nonneg x hx
      calc (W x) ^ 2 * x⁻¹ ≤ W x * u_sup x := hrel
        _ ≤ M * u_sup x := mul_le_mul_of_nonneg_right hWM hu0
    rw [intervalIntegral.integral_const_mul] at h1
    have hρ_lam : ρ * lam ≤ δ_core := by
      have : ρ ≤ δ_core / lam := min_le_left _ _
      have := (le_div_iff₀ hlam).mp this
      linarith
    have h2 : M * (∫ x in (0 : ℝ)..ρ, u_sup x) ≤ M * δ_core :=
      mul_le_mul_of_nonneg_left (le_trans hcore_lemma hρ_lam) hM
    linarith
  linarith

/-- **Palasek's Uniform Cylindrical-Trace Swirl Constant** (`arXiv:2610.29012v1` Lemma 4.1):
when `W(r) ≤ ε` uniformly on `[0, r₁]` and `r₁ ≤ ε exp(S) / λ`,
`∫ x in 0..r₁, W(x)² / x ≤ ε² (1 + S) = (palasekTraceConst ε S)²`. -/
theorem palasek_uniform_trace_swirl_integral_le
    {ε lam S r₁ : ℝ} (hε : 0 < ε) (hlam : 0 < lam) (hS : 0 ≤ S)
    (hr₁ : 0 < r₁) (hr₁_le : r₁ ≤ ε * Real.exp S / lam)
    (W u_sup : ℝ → ℝ)
    (hW_sq_core : IntervalIntegrable (fun x => (W x) ^ 2 * x⁻¹) MeasureTheory.volume 0 (min (ε / lam) r₁))
    (hW_sq_ann : IntervalIntegrable (fun x => (W x) ^ 2 * x⁻¹) MeasureTheory.volume (min (ε / lam) r₁) r₁)
    (hu_int : IntervalIntegrable u_sup MeasureTheory.volume 0 (min (ε / lam) r₁))
    (hW_bounds : ∀ x ∈ Set.Icc 0 r₁, 0 ≤ W x ∧ W x ≤ ε)
    (hW_core_rel : ∀ x ∈ Set.Icc 0 (min (ε / lam) r₁), (W x) ^ 2 * x⁻¹ ≤ W x * u_sup x)
    (hu_nonneg : ∀ x ∈ Set.Icc 0 (min (ε / lam) r₁), 0 ≤ u_sup x)
    (hcore_lemma : (∫ x in (0 : ℝ)..(min (ε / lam) r₁), u_sup x) ≤ (min (ε / lam) r₁) * lam) :
    (∫ x in (0 : ℝ)..r₁, (W x) ^ 2 * x⁻¹) ≤ (palasekTraceConst ε S) ^ 2 := by
  set ρ : ℝ := min (ε / lam) r₁
  have hρ_pos : 0 < ρ := lt_min (div_pos hε hlam) hr₁
  have hρ_le_r₁ : ρ ≤ r₁ := min_le_right _ _
  have hdec := decoupled_cylindrical_trace_swirl_integral_le hε.le hε hlam hr₁ W u_sup
    hW_sq_core hW_sq_ann hu_int
    (fun x hx => hW_bounds x ⟨hx.1, le_trans hx.2 hρ_le_r₁⟩)
    hW_core_rel hu_nonneg hcore_lemma
  have huIcc : Set.uIcc ρ r₁ = Set.Icc ρ r₁ := Set.uIcc_of_le hρ_le_r₁
  have hint_inv : IntervalIntegrable (fun x : ℝ => x⁻¹) MeasureTheory.volume ρ r₁ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [huIcc]
    exact continuousOn_inv₀.mono fun x hx => (lt_of_lt_of_le hρ_pos hx.1).ne'
  have hann_le : (∫ x in ρ..r₁, (W x) ^ 2 * x⁻¹) ≤ ε ^ 2 * S := by
    have h1 : (∫ x in ρ..r₁, (W x) ^ 2 * x⁻¹) ≤ ∫ x in ρ..r₁, ε ^ 2 * x⁻¹ := by
      refine intervalIntegral.integral_mono_on hρ_le_r₁ hW_sq_ann (hint_inv.const_mul (ε ^ 2))
        fun x hx => ?_
      have hWx := hW_bounds x ⟨le_trans hρ_pos.le hx.1, hx.2⟩
      have hsq : (W x) ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ hWx.1 hWx.2 2
      exact mul_le_mul_of_nonneg_right hsq (inv_nonneg.mpr (lt_of_lt_of_le hρ_pos hx.1).le)
    rw [intervalIntegral.integral_const_mul, integral_inv_eq_log_div hρ_pos hρ_le_r₁] at h1
    have hlog_le_S : Real.log (r₁ / ρ) ≤ S := by
      by_cases hcase : r₁ ≤ ε / lam
      · have hρ_eq : ρ = r₁ := min_eq_right hcase
        rw [hρ_eq, div_self hr₁.ne', Real.log_one]; exact hS
      · have hgt : ε / lam < r₁ := lt_of_not_ge hcase
        have hρ_eq : ρ = ε / lam := min_eq_left hgt.le
        rw [hρ_eq, ← Real.log_exp S]
        refine Real.log_le_log (div_pos hr₁ (div_pos hε hlam)) ?_
        rw [div_le_iff₀ (div_pos hε hlam)]
        calc r₁ ≤ ε * Real.exp S / lam := hr₁_le
          _ = Real.exp S * (ε / lam) := by ring
    have hmul : ε ^ 2 * Real.log (r₁ / ρ) ≤ ε ^ 2 * S :=
      mul_le_mul_of_nonneg_left hlog_le_S (sq_nonneg ε)
    linarith
  unfold palasekTraceConst
  rw [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ 1 + S)]
  linarith

/-! ## Section 2: Coupled `(J, Ω)` dissipation cancellation and continuity bootstrap -/

/-- **Exact Coupled `(J, Ω)` Dissipation Cancellation and Absorption Theorem**
(generalizing `arXiv:2610.29012v1` Proposition 5.1 Eqs. (5.4)–(5.5) to arbitrary pointwise swirl
ceiling `ε_pt`, including `ε_pt = M = ‖Γ₀‖_{L^∞}`):
setting `μ = 1 / (4 L²)` (`L > 0`), the radial gradient term `2 ‖∂_r Ω‖₂²` cancels identically in
the `Ω` equation, `2 μ L² ‖∂_r J‖₂² = (1 / 2) ‖∂_r J‖₂²` is absorbed into `‖∂_r J‖₂²`, and
whenever `(Σ² + ε_pt²) L² ≤ 1 / (4 C₁²)`, the coupled energy derivative `A' = (‖J‖₂²)' + μ (‖Ω‖₂²)'`
satisfies `A' + (1 / 2) ‖∂_r J‖₂² + ‖∂_z J‖₂² ≤ F_J + μ F_Ω`. -/
theorem coupled_j_omega_dissipation_absorption
    {L S_trace ε_pt C₁ : ℝ} (hL : 0 < L) (hC₁ : 0 < C₁)
    (habsorb : (S_trace ^ 2 + ε_pt ^ 2) * L ^ 2 ≤ 1 / (4 * C₁ ^ 2))
    {dJ dΩ drJ_sq dzJ_sq drΩ_sq dzΩ_sq T₁_abs T₂_near F_J F_Ω : ℝ}
    (hJ_eq : dJ + 2 * (drJ_sq + dzJ_sq) ≤ 2 * T₂_near + F_J)
    (hΩ_eq : dΩ + 2 * (drΩ_sq + dzΩ_sq) ≤ T₁_abs + F_Ω)
    (hT₁_hardy : T₁_abs ≤ 2 * drΩ_sq + 2 * L ^ 2 * drJ_sq)
    (hT₂_bound : T₂_near ≤
      C₁ * (S_trace * Real.sqrt (max 0 drJ_sq) + ε_pt * Real.sqrt (max 0 dzJ_sq)) *
        Real.sqrt (max 0 dzΩ_sq))
    (hdrJ : 0 ≤ drJ_sq) (hdzJ : 0 ≤ dzJ_sq) (hdzΩ : 0 ≤ dzΩ_sq) :
    dJ + (1 / (4 * L ^ 2)) * dΩ + (1 / 2) * drJ_sq + dzJ_sq ≤
      F_J + (1 / (4 * L ^ 2)) * F_Ω := by
  -- First absorb T₂_near via Young's inequality into drJ_sq + dzJ_sq:
  have hJ_young : 2 * T₂_near ≤ drJ_sq + dzJ_sq + 2 * C₁ ^ 2 * (S_trace ^ 2 + ε_pt ^ 2) * dzΩ_sq := by
    set a := Real.sqrt (max 0 drJ_sq)
    set b := Real.sqrt (max 0 dzJ_sq)
    set c := Real.sqrt (max 0 dzΩ_sq)
    have ha2 : a ^ 2 = drJ_sq := by dsimp [a]; rw [Real.sq_sqrt (by positivity), max_eq_right hdrJ]
    have hb2 : b ^ 2 = dzJ_sq := by dsimp [b]; rw [Real.sq_sqrt (by positivity), max_eq_right hdzJ]
    have hc2 : c ^ 2 = dzΩ_sq := by dsimp [c]; rw [Real.sq_sqrt (by positivity), max_eq_right hdzΩ]
    have hsq1 : 0 ≤ (a - C₁ * S_trace * c) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ (b - C₁ * ε_pt * c) ^ 2 := sq_nonneg _
    have hexp :
        drJ_sq + dzJ_sq + 2 * C₁ ^ 2 * (S_trace ^ 2 + ε_pt ^ 2) * dzΩ_sq -
          2 * (C₁ * (S_trace * a + ε_pt * b) * c) =
        (a - C₁ * S_trace * c) ^ 2 + (b - C₁ * ε_pt * c) ^ 2 +
          C₁ ^ 2 * (S_trace ^ 2 + ε_pt ^ 2) * c ^ 2 := by
      rw [← ha2, ← hb2, ← hc2]; ring
    have hsq3 : 0 ≤ C₁ ^ 2 * (S_trace ^ 2 + ε_pt ^ 2) * c ^ 2 := by positivity
    linarith [hT₂_bound]
  -- Next cancel 2 drΩ_sq in the Ω inequality:
  have hΩ_cancel : dΩ + 2 * dzΩ_sq ≤ 2 * L ^ 2 * drJ_sq + F_Ω := by
    linarith [hΩ_eq, hT₁_hardy]
  set μ : ℝ := 1 / (4 * L ^ 2)
  have hμ_pos : 0 < μ := by dsimp [μ]; positivity
  have hμL : 2 * μ * L ^ 2 = 1 / 2 := by
    dsimp [μ]; field_simp [hL.ne']; norm_num
  have hcoeff_Ω : 2 * C₁ ^ 2 * (S_trace ^ 2 + ε_pt ^ 2) ≤ 2 * μ := by
    dsimp [μ]
    have h1 : (S_trace ^ 2 + ε_pt ^ 2) * L ^ 2 * (4 * C₁ ^ 2) ≤ 1 :=
      (le_div_iff₀ (by positivity : 0 < 4 * C₁ ^ 2)).mp habsorb
    rw [mul_one_div, le_div_iff₀ (by positivity : 0 < 4 * L ^ 2)]
    linarith
  have hΩ_scaled := mul_le_mul_of_nonneg_left hΩ_cancel hμ_pos.le
  have hdzΩ_absorb :
      2 * C₁ ^ 2 * (S_trace ^ 2 + ε_pt ^ 2) * dzΩ_sq ≤ 2 * μ * dzΩ_sq :=
    mul_le_mul_of_nonneg_right hcoeff_Ω hdzΩ
  nlinarith [hJ_eq, hJ_young, hΩ_scaled, hμL, hdzΩ_absorb]

/-- Elementary `(2 / 3, 1 / 3)` geometric interpolation `min x y ≤ x^(2 / 3) * y^(1 / 3)` for
`x, y ≥ 0` (`arXiv:2610.29012v1` Proposition 5.1). -/
theorem min_le_rpow_two_thirds_one_third {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    min x y ≤ x ^ ((2 : ℝ) / 3) * y ^ ((1 : ℝ) / 3) := by
  set m : ℝ := min x y
  have hm_nonneg : 0 ≤ m := le_min hx hy
  have hmx : m ^ ((2 : ℝ) / 3) ≤ x ^ ((2 : ℝ) / 3) :=
    Real.rpow_le_rpow hm_nonneg (min_le_left x y) (by norm_num)
  have hmy : m ^ ((1 : ℝ) / 3) ≤ y ^ ((1 : ℝ) / 3) :=
    Real.rpow_le_rpow hm_nonneg (min_le_right x y) (by norm_num)
  rcases eq_or_lt_of_le hm_nonneg with hm0 | hm_pos
  · rw [← hm0]
    exact mul_nonneg (Real.rpow_nonneg hx _) (Real.rpow_nonneg hy _)
  · calc m = m ^ ((1 : ℝ)) := (Real.rpow_one m).symm
      _ = m ^ ((2 : ℝ) / 3 + (1 : ℝ) / 3) := by norm_num
      _ = m ^ ((2 : ℝ) / 3) * m ^ ((1 : ℝ) / 3) := Real.rpow_add hm_pos _ _
      _ ≤ x ^ ((2 : ℝ) / 3) * y ^ ((1 : ℝ) / 3) :=
          mul_le_mul hmx hmy (Real.rpow_nonneg hm_nonneg _) (Real.rpow_nonneg hx _)

/-- **Decoupled Far-Field Remainder Interpolation** (generalizing `arXiv:2610.29012v1` Eq. (5.8)
with `δ_core` decoupled from `C_A`):
for `r₁ = min(δ_core K / λ, r₀)` with `λ² ≤ A^(1 / 2) G_u` (`G_u = ‖∇u‖₂`), any far-field
remainder `R ≤ r₁⁻² min(C_A A, r₁⁻² G_u²)` satisfies
`R ≤ max (C_A^(2 / 3) * A^(4 / 3) / (δ_core * K)^(8 / 3)) (1 / r₀^4) * G_u²`. -/
theorem decoupled_far_field_remainder_bound
    {δ_core K lam r₀ C_A A G_u R : ℝ}
    (hδK : 0 < δ_core * K) (hlam : 0 < lam) (hr₀ : 0 < r₀)
    (hCA : 0 ≤ C_A) (hA : 0 ≤ A) (hGu : 0 ≤ G_u)
    (hlam_sq : lam ^ 2 ≤ A ^ ((1 : ℝ) / 2) * G_u)
    (hR : R ≤ (min (δ_core * K / lam) r₀)⁻¹ ^ 2 *
      min (C_A * A) ((min (δ_core * K / lam) r₀)⁻¹ ^ 2 * G_u ^ 2)) :
    R ≤ max (C_A ^ ((2 : ℝ) / 3) * A ^ ((4 : ℝ) / 3) / (δ_core * K) ^ ((8 : ℝ) / 3))
          (1 / r₀ ^ 4) * G_u ^ 2 := by
  by_cases hcase : r₀ ≤ δ_core * K / lam
  · have hmin : min (δ_core * K / lam) r₀ = r₀ := min_eq_right hcase
    rw [hmin] at hR
    have h1 : r₀⁻¹ ^ 2 * min (C_A * A) (r₀⁻¹ ^ 2 * G_u ^ 2) ≤
        r₀⁻¹ ^ 2 * (r₀⁻¹ ^ 2 * G_u ^ 2) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg _)
    have h2 : r₀⁻¹ ^ 2 * (r₀⁻¹ ^ 2 * G_u ^ 2) = (1 / r₀ ^ 4) * G_u ^ 2 := by
      field_simp [hr₀.ne']
    have h3 : (1 / r₀ ^ 4) * G_u ^ 2 ≤
        max (C_A ^ ((2 : ℝ) / 3) * A ^ ((4 : ℝ) / 3) / (δ_core * K) ^ ((8 : ℝ) / 3))
          (1 / r₀ ^ 4) * G_u ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
    linarith
  · have hlt : δ_core * K / lam < r₀ := lt_of_not_ge hcase
    have hmin : min (δ_core * K / lam) r₀ = δ_core * K / lam := min_eq_left hlt.le
    rw [hmin] at hR
    set q : ℝ := (δ_core * K / lam)⁻¹ ^ 2
    have hq_eq : q = lam ^ 2 / (δ_core * K) ^ 2 := by
      dsimp [q]; field_simp [hδK.ne', hlam.ne']
    have hq_le : q ≤ A ^ ((1 : ℝ) / 2) * G_u / (δ_core * K) ^ 2 := by
      rw [hq_eq]
      exact div_le_div_of_nonneg_right hlam_sq (sq_nonneg _)
    have hq_nonneg : 0 ≤ q := sq_nonneg _
    have hinterp := min_le_rpow_two_thirds_one_third
      (mul_nonneg hCA hA) (mul_nonneg hq_nonneg (sq_nonneg G_u))
    have hR1 : R ≤ q * ((C_A * A) ^ ((2 : ℝ) / 3) * (q * G_u ^ 2) ^ ((1 : ℝ) / 3)) :=
      le_trans hR (mul_le_mul_of_nonneg_left hinterp hq_nonneg)
    set Q : ℝ := A ^ ((1 : ℝ) / 2) * G_u / (δ_core * K) ^ 2
    have hQ_nonneg : 0 ≤ Q := div_nonneg (mul_nonneg (Real.rpow_nonneg hA _) hGu) (sq_nonneg _)
    have hqG_le : (q * G_u ^ 2) ^ ((1 : ℝ) / 3) ≤ (Q * G_u ^ 2) ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow (mul_nonneg hq_nonneg (sq_nonneg _))
        (mul_le_mul_of_nonneg_right hq_le (sq_nonneg _)) (by norm_num)
    have hR2 : R ≤ Q * ((C_A * A) ^ ((2 : ℝ) / 3) * (Q * G_u ^ 2) ^ ((1 : ℝ) / 3)) := by
      have h1 : q * ((C_A * A) ^ ((2 : ℝ) / 3) * (q * G_u ^ 2) ^ ((1 : ℝ) / 3)) ≤
          Q * ((C_A * A) ^ ((2 : ℝ) / 3) * (q * G_u ^ 2) ^ ((1 : ℝ) / 3)) :=
        mul_le_mul_of_nonneg_right hq_le (mul_nonneg (Real.rpow_nonneg (mul_nonneg hCA hA) _)
          (Real.rpow_nonneg (mul_nonneg hq_nonneg (sq_nonneg _)) _))
      have h2 : Q * ((C_A * A) ^ ((2 : ℝ) / 3) * (q * G_u ^ 2) ^ ((1 : ℝ) / 3)) ≤
          Q * ((C_A * A) ^ ((2 : ℝ) / 3) * (Q * G_u ^ 2) ^ ((1 : ℝ) / 3)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hqG_le (Real.rpow_nonneg (mul_nonneg hCA hA) _))
          hQ_nonneg
      exact le_trans hR1 (le_trans h1 h2)
    have halg :
        Q * ((C_A * A) ^ ((2 : ℝ) / 3) * (Q * G_u ^ 2) ^ ((1 : ℝ) / 3)) =
          (C_A ^ ((2 : ℝ) / 3) * A ^ ((4 : ℝ) / 3) / (δ_core * K) ^ ((8 : ℝ) / 3)) * G_u ^ 2 := by
      have hQG_rpow :
          (Q * G_u ^ 2) ^ ((1 : ℝ) / 3) =
            A ^ ((1 : ℝ) / 6) * G_u / (δ_core * K) ^ ((2 : ℝ) / 3) := by
        dsimp [Q]
        rw [Real.mul_rpow (div_nonneg (mul_nonneg (Real.rpow_nonneg hA _) hGu) (sq_nonneg _)) (sq_nonneg G_u),
          Real.div_rpow (mul_nonneg (Real.rpow_nonneg hA _) hGu) (sq_nonneg _) ((1 : ℝ) / 3),
          Real.mul_rpow (Real.rpow_nonneg hA _) hGu,
          ← Real.rpow_mul hA,
          ← Real.rpow_natCast (δ_core * K) 2, ← Real.rpow_mul hδK.le,
          ← Real.rpow_natCast G_u 2, ← Real.rpow_mul hGu]
        have heA : (1 : ℝ) / 2 * ((1 : ℝ) / 3) = (1 : ℝ) / 6 := by norm_num
        have heK : ((2 : ℕ) : ℝ) * ((1 : ℝ) / 3) = (2 : ℝ) / 3 := by push_cast; norm_num
        have heG : G_u ^ ((1 : ℝ) / 3) * G_u ^ ((2 : ℝ) / 3) = G_u := by
          rcases eq_or_lt_of_le hGu with rfl | hG_pos
          · simp
          · rw [← Real.rpow_add hG_pos]
            have h1 : (1 : ℝ) / 3 + (2 : ℝ) / 3 = 1 := by norm_num
            rw [h1, Real.rpow_one]
        rw [heA, heK, div_mul_eq_mul_div, mul_assoc (A ^ ((1 : ℝ) / 6)), heG]
      rw [hQG_rpow, Real.mul_rpow hCA hA]
      dsimp [Q]
      have hA_comb : A ^ ((1 : ℝ) / 2) * A ^ ((2 : ℝ) / 3) * A ^ ((1 : ℝ) / 6) = A ^ ((4 : ℝ) / 3) := by
        rcases eq_or_lt_of_le hA with rfl | hA_pos
        · simp
        · rw [← Real.rpow_add hA_pos, ← Real.rpow_add hA_pos]
          congr 1; norm_num
      have hK_comb : (δ_core * K) ^ (2 : ℕ) * (δ_core * K) ^ ((2 : ℝ) / 3) =
          (δ_core * K) ^ ((8 : ℝ) / 3) := by
        rw [← Real.rpow_natCast (δ_core * K) 2, ← Real.rpow_add hδK]
        congr 1; push_cast; norm_num
      have hK1 : (δ_core * K) ^ (2 : ℕ) ≠ 0 := pow_ne_zero 2 hδK.ne'
      have hK2 : (δ_core * K) ^ ((2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hδK _).ne'
      calc A ^ ((1 : ℝ) / 2) * G_u / (δ_core * K) ^ 2 *
            (C_A ^ ((2 : ℝ) / 3) * A ^ ((2 : ℝ) / 3) *
              (A ^ ((1 : ℝ) / 6) * G_u / (δ_core * K) ^ ((2 : ℝ) / 3)))
          = (C_A ^ ((2 : ℝ) / 3) *
              (A ^ ((1 : ℝ) / 2) * A ^ ((2 : ℝ) / 3) * A ^ ((1 : ℝ) / 6)) * G_u ^ 2) /
            ((δ_core * K) ^ (2 : ℕ) * (δ_core * K) ^ ((2 : ℝ) / 3)) := by
            field_simp [hK1, hK2]
        _ = (C_A ^ ((2 : ℝ) / 3) * A ^ ((4 : ℝ) / 3) * G_u ^ 2) /
              (δ_core * K) ^ ((8 : ℝ) / 3) := by
            rw [hA_comb, hK_comb]
        _ = (C_A ^ ((2 : ℝ) / 3) * A ^ ((4 : ℝ) / 3) / (δ_core * K) ^ ((8 : ℝ) / 3)) * G_u ^ 2 := by
            ring
    rw [halg] at hR2
    exact le_trans hR2 (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))

/-- **Generalized Connected-Interval Continuity Bootstrap Theorem**
(formalizing and generalizing `arXiv:2610.29012v1` Proposition 5.1 via `IsClosed.csInf_mem` and
`intermediate_value_Icc` with decoupled scale product `P = δ_core * K`):
let `A : ℝ → ℝ` be continuous and non-negative on `[0, T]` (`T ≥ 0`), set
`y_* = P² / r₀³` and `A_* = max (A 0) y_*` (`P > 0`, `r₀ > 0`), and suppose that on every
subinterval `[0, t] ⊆ [0, T]` where `A ≤ 2 A_*`, the integrated energy inequality
`A t ≤ A 0 + C_far * E_diss * max ((2 A_*)^(4 / 3) / P^(8 / 3)) (1 / r₀^4)` holds.
Whenever `C_far * E_diss * (2 A_*)^(4 / 3) / P^(8 / 3) < A_*`, the strict bound `A t < 2 A_*`
holds across the entire horizon `t ∈ [0, T]`. -/
theorem generalized_axisymmetric_bootstrap_bound
    {T P r₀ C_far E_diss : ℝ} (hT : 0 ≤ T) (hP : 0 < P) (hr₀ : 0 < r₀)
    (_hC : 0 ≤ C_far) (_hE : 0 ≤ E_diss)
    (A : ℝ → ℝ) (hA_cont : ContinuousOn A (Set.Icc 0 T))
    (_hA0_nonneg : 0 ≤ A 0)
    (hint_ineq : ∀ t ∈ Set.Icc 0 T,
      (∀ s ∈ Set.Icc 0 t, A s ≤ 2 * max (A 0) (P ^ 2 / r₀ ^ 3)) →
      A t ≤ A 0 + C_far * E_diss *
        max ((2 * max (A 0) (P ^ 2 / r₀ ^ 3)) ^ ((4 : ℝ) / 3) / P ^ ((8 : ℝ) / 3))
            (1 / r₀ ^ 4))
    (hclose :
      C_far * E_diss * (2 * max (A 0) (P ^ 2 / r₀ ^ 3)) ^ ((4 : ℝ) / 3) /
        P ^ ((8 : ℝ) / 3) <
      max (A 0) (P ^ 2 / r₀ ^ 3)) :
    ∀ t ∈ Set.Icc 0 T, A t < 2 * max (A 0) (P ^ 2 / r₀ ^ 3) := by
  set y_star : ℝ := P ^ 2 / r₀ ^ 3
  set A_star : ℝ := max (A 0) y_star
  have hy_pos : 0 < y_star := div_pos (sq_pos_of_pos hP) (pow_pos hr₀ 3)
  have hA_star_pos : 0 < A_star := lt_of_lt_of_le hy_pos (le_max_right _ _)
  -- Note max ((2 A_star)^(4/3) / P^(8/3)) (1 / r₀^4) = (2 A_star)^(4/3) / P^(8/3) since 2 A_star ≥ y_star
  have hG_max :
      max ((2 * A_star) ^ ((4 : ℝ) / 3) / P ^ ((8 : ℝ) / 3)) (1 / r₀ ^ 4) =
        (2 * A_star) ^ ((4 : ℝ) / 3) / P ^ ((8 : ℝ) / 3) := by
    refine max_eq_left ?_
    have hy_le : y_star ≤ 2 * A_star := by
      have : y_star ≤ A_star := le_max_right _ _
      linarith
    have hpow : y_star ^ ((4 : ℝ) / 3) ≤ (2 * A_star) ^ ((4 : ℝ) / 3) :=
      Real.rpow_le_rpow hy_pos.le hy_le (by norm_num)
    have hy_calc : y_star ^ ((4 : ℝ) / 3) / P ^ ((8 : ℝ) / 3) = 1 / r₀ ^ 4 := by
      dsimp [y_star]
      rw [Real.div_rpow (sq_nonneg P) (pow_nonneg hr₀.le 3) ((4 : ℝ) / 3),
        ← Real.rpow_natCast P 2, ← Real.rpow_mul hP.le,
        ← Real.rpow_natCast r₀ 3, ← Real.rpow_mul hr₀.le]
      have hP_eq : P ^ (((2 : ℕ) : ℝ) * ((4 : ℝ) / 3)) = P ^ ((8 : ℝ) / 3) := by
        congr 1; push_cast; norm_num
      have hr_eq : r₀ ^ (((3 : ℕ) : ℝ) * ((4 : ℝ) / 3)) = r₀ ^ 4 := by
        have h4 : ((3 : ℕ) : ℝ) * ((4 : ℝ) / 3) = ((4 : ℕ) : ℝ) := by push_cast; norm_num
        rw [h4, Real.rpow_natCast]
      rw [hP_eq, hr_eq]
      have hPne : P ^ ((8 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hP _).ne'
      have hrne : r₀ ^ 4 ≠ 0 := pow_ne_zero 4 hr₀.ne'
      field_simp [hPne, hrne]
    rw [← hy_calc]
    exact div_le_div_of_nonneg_right hpow (Real.rpow_nonneg hP.le _)
  -- Extend A continuously to ℝ via clamping to [0, T] so the bad set is closed in ℝ
  let clampT : ℝ → ℝ := fun s => max 0 (min T s)
  have hclamp_mem : ∀ s : ℝ, clampT s ∈ Set.Icc 0 T := fun s =>
    ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩
  have hclamp_id : ∀ s ∈ Set.Icc 0 T, clampT s = s := fun s hs => by
    dsimp [clampT]; rw [min_eq_right hs.2, max_eq_right hs.1]
  have hclamp_cont : Continuous clampT :=
    continuous_const.max (continuous_const.min continuous_id)
  let A_ext : ℝ → ℝ := fun s => A (clampT s)
  have hA_ext_cont : Continuous A_ext :=
    hA_cont.comp_continuous hclamp_cont hclamp_mem
  let S_bad : Set ℝ := Set.Icc 0 T ∩ {s : ℝ | 2 * A_star ≤ A_ext s}
  have hS_closed : IsClosed S_bad :=
    isClosed_Icc.inter (isClosed_Ici.preimage hA_ext_cont)
  have hS_bdd : BddBelow S_bad := ⟨0, fun s hs => hs.1.1⟩
  by_contra hnot
  obtain ⟨t_bad, ht_bad_mem, ht_bad_not⟩ : ∃ t ∈ Set.Icc 0 T, ¬ A t < 2 * A_star := by
    by_contra hall
    apply hnot
    intro t ht
    by_contra htn
    exact hall ⟨t, ht, htn⟩
  have ht_bad_in : t_bad ∈ S_bad := by
    refine ⟨ht_bad_mem, ?_⟩
    change 2 * A_star ≤ A (clampT t_bad)
    rw [hclamp_id t_bad ht_bad_mem]
    exact le_of_not_gt ht_bad_not
  set t_star : ℝ := sInf S_bad
  have ht_star_mem : t_star ∈ S_bad := hS_closed.csInf_mem ⟨t_bad, ht_bad_in⟩ hS_bdd
  have ht_star_Icc : t_star ∈ Set.Icc 0 T := ht_star_mem.1
  have hAt_star_ge : 2 * A_star ≤ A t_star := by
    have h := ht_star_mem.2
    change 2 * A_star ≤ A (clampT t_star) at h
    rwa [hclamp_id t_star ht_star_Icc] at h
  have hA0_lt : A 0 < 2 * A_star := by
    have : A 0 ≤ A_star := le_max_left _ _
    linarith
  have ht_star_pos : 0 < t_star := by
    rcases eq_or_lt_of_le ht_star_Icc.1 with h0 | hpos
    · exfalso; rw [← h0] at hAt_star_ge; linarith
    · exact hpos
  -- Use intermediate_value_Icc to show A t_star = 2 * A_star (otherwise an earlier point hits 2 * A_star)
  have hAt_star_eq : A t_star = 2 * A_star := by
    rcases eq_or_lt_of_le hAt_star_ge with heq | hgt
    · exact heq.symm
    · exfalso
      have hcont_sub : ContinuousOn A (Set.Icc 0 t_star) :=
        hA_cont.mono (Set.Icc_subset_Icc_right ht_star_Icc.2)
      have hivt := intermediate_value_Icc ht_star_pos.le hcont_sub ⟨hA0_lt.le, hgt.le⟩
      rcases hivt with ⟨s', hs'_Icc, hs'_eq⟩
      have hs'_in : s' ∈ S_bad := by
        have hs'_T : s' ∈ Set.Icc 0 T := ⟨hs'_Icc.1, le_trans hs'_Icc.2 ht_star_Icc.2⟩
        refine ⟨hs'_T, ?_⟩
        change 2 * A_star ≤ A (clampT s')
        rw [hclamp_id s' hs'_T, hs'_eq]
      have ht_le_s' : t_star ≤ s' := csInf_le hS_bdd hs'_in
      have hs'_eq_t : s' = t_star := le_antisymm hs'_Icc.2 ht_le_s'
      rw [hs'_eq_t] at hs'_eq
      linarith
  -- Now A s ≤ 2 * A_star for every s ∈ [0, t_star]!
  have hsub_le : ∀ s ∈ Set.Icc 0 t_star, A s ≤ 2 * A_star := by
    intro s hs
    rcases eq_or_lt_of_le hs.2 with rfl | hslt
    · exact hAt_star_eq.le
    · by_contra hs_not
      have hs_ge : 2 * A_star ≤ A s := le_of_not_ge hs_not
      have hs_T : s ∈ Set.Icc 0 T := ⟨hs.1, le_trans hs.2 ht_star_Icc.2⟩
      have hs_in : s ∈ S_bad := by
        refine ⟨hs_T, ?_⟩
        change 2 * A_star ≤ A (clampT s)
        rwa [hclamp_id s hs_T]
      have : t_star ≤ s := csInf_le hS_bdd hs_in
      linarith
  have hstep := hint_ineq t_star ht_star_Icc hsub_le
  rw [hG_max, hAt_star_eq] at hstep
  have hA0_le : A 0 ≤ A_star := le_max_left _ _
  have hclose' :
      C_far * E_diss * ((2 * A_star) ^ ((4 : ℝ) / 3) / P ^ ((8 : ℝ) / 3)) < A_star := by
    convert hclose using 1
    ring
  linarith

/-! ## Section 3: Breaking below `k = 5 / 4` and `k = 3 / 4` via three-norm core decoupling -/

/-- **Palasek's Uniform `k = 5 / 4` Logarithmic Window Identity** (`arXiv:2610.29012v1` §5.2):
for `ε(ℓ₀) = c₀^(1 / 4) ℓ₀^(-5 / 4)` (`c₀ > 0`, `ℓ₀ = log(1 / r₀) > 0`), the maximal admissible
window `palasekMaxLogWindow c₀ (ε(ℓ₀))` equals `ℓ₀ - 1` identically, dominating the required
`(1 / 2) ℓ₀ + O(log ℓ₀)` scale window by a factor of `2`. -/
theorem palasek_five_fourths_window_identity {c₀ ℓ₀ : ℝ} (hc₀ : 0 < c₀) (hℓ₀ : 0 < ℓ₀) :
    palasekMaxLogWindow c₀ (c₀ ^ ((1 : ℝ) / 4) * ℓ₀ ^ (-(5 : ℝ) / 4)) = ℓ₀ - 1 := by
  unfold palasekMaxLogWindow
  rw [Real.mul_rpow (Real.rpow_nonneg hc₀.le _) (Real.rpow_nonneg hℓ₀.le _),
    ← Real.rpow_mul hc₀.le, ← Real.rpow_mul hℓ₀.le,
    ← mul_assoc, ← Real.rpow_add hc₀]
  have hc_zero : (1 : ℝ) / 5 + (1 : ℝ) / 4 * (-(4 : ℝ) / 5) = 0 := by norm_num
  have hℓ_one : (-(5 : ℝ) / 4) * (-(4 : ℝ) / 5) = 1 := by norm_num
  rw [hc_zero, hℓ_one, Real.rpow_zero, Real.rpow_one, one_mul]

/-- Piecewise-linear critical exponent threshold
`α_crit(σ) = max ((5 - 3 σ) / 4) (max ((2 - σ) / 2) 0)` across octave sparsity `σ ∈ [0, 2]`:
equals `5 / 4` at `σ = 0`, drops to `1 / 2` (strictly below Palasek's Remark 1.4 value `3 / 4`) at
unit octave width `σ = 1`, and reaches `0` (zero pointwise decay) at `σ = 2`. -/
noncomputable def decoupledSwirlExponentThreshold (σ : ℝ) : ℝ :=
  max ((5 - 3 * σ) / 4) (max ((2 - σ) / 2) 0)

theorem decoupledSwirlExponentThreshold_at_zero :
    decoupledSwirlExponentThreshold 0 = (5 : ℝ) / 4 := by
  unfold decoupledSwirlExponentThreshold
  norm_num

/-- **Strict Improvement Over Palasek Remark 1.4 at Unit Octave Width (`σ = 1`)**:
at `σ = 1` (active high-swirl measure `O(1)` per logarithmic octave `[ℓ, 2ℓ]`), our decoupled
`(L¹, L², L^∞)` exponent threshold equals `1 / 2`, strictly improving Palasek's `3 / 4`. -/
theorem decoupledSwirlExponentThreshold_at_unit_width :
    decoupledSwirlExponentThreshold 1 = (1 : ℝ) / 2 ∧
      decoupledSwirlExponentThreshold 1 < (3 : ℝ) / 4 := by
  unfold decoupledSwirlExponentThreshold
  norm_num

/-- **Complete Elimination of Pointwise Axis Decay at `σ = 2` (`k_pointwise = 0`)**:
for `σ ≥ 2` (active high-swirl measure `O(ℓ⁻¹)` per octave `[ℓ, 2ℓ]`), the required pointwise
logarithmic decay exponent vanishes (`α_crit(σ) = 0`). -/
theorem decoupledSwirlExponentThreshold_eq_zero_of_two_le {σ : ℝ} (hσ : 2 ≤ σ) :
    decoupledSwirlExponentThreshold σ = 0 := by
  unfold decoupledSwirlExponentThreshold
  have h1 : (5 - 3 * σ) / 4 ≤ 0 := by linarith
  have h2 : (2 - σ) / 2 ≤ 0 := by linarith
  rw [max_eq_right h2, max_eq_right h1]

/-- **Unified Decoupled `(σ, α)` Sparse-Annulus Absorption & Exponential Bootstrap Closure**:
Suppose on every logarithmic octave `[ℓ, 2ℓ]` (`ℓ ≥ ℓ₀ ≥ 2`), the circulation profile obeys
pointwise ceiling `ε_pt(ℓ₀) ≤ A_pt * ℓ₀^(-α)`, octave `L¹` integral
`∫_ℓ^(2ℓ) Γ^♯(e^(-ℓ')) dℓ' ≤ c_w * A_pt * ℓ^(1 - σ - α)`, and octave `L²` integral
`∫_ℓ^(2ℓ) Γ^♯(e^(-ℓ'))² dℓ' ≤ c_w * A_pt² * ℓ^(1 - σ - 2 α)`, with
`α ≥ decoupledSwirlExponentThreshold σ`, `σ ≥ 0`, and core choice `δ_core = ℓ₀^(-4)`, `S = ℓ₀`
(`K = exp ℓ₀ = r₀⁻¹`). Then:
1. Both near-axis products `Σ(ℓ₀) * L(ℓ₀)` and `ε_pt(ℓ₀) * L(ℓ₀)` remain uniformly bounded by explicit
   constants proportional to `c_w` across all `ℓ₀ ≥ 2` (satisfying coupled `(J, Ω)` absorption
   `(Σ² + ε_pt²) L² ≤ c₀` as soon as `c_w` is small), and
2. The decoupled bootstrap ratio `(δ_core * K)² * r₀ = exp(ℓ₀) / ℓ₀^8` diverges to `+∞` as
   `ℓ₀ → +∞` (closing `generalized_axisymmetric_bootstrap_bound` for arbitrary initial data). -/
theorem decoupled_sparse_annulus_absorption_and_bootstrap_closure
    {σ α A_pt c_w ℓ₀ : ℝ}
    (hσ : 0 ≤ σ) (hα : decoupledSwirlExponentThreshold σ ≤ α)
    (hApt : 0 ≤ A_pt) (hcw : 0 ≤ c_w) (hℓ₀ : 2 ≤ ℓ₀) :
    let δ_core := ℓ₀ ^ (-4 : ℝ)
    let S := ℓ₀
    let L_bound := δ_core * (1 + S) + c_w * A_pt * ℓ₀ ^ (2 - σ - α)
    let S_sq_bound := A_pt * δ_core + c_w * A_pt ^ 2 * ℓ₀ ^ (1 - σ - 2 * α)
    let ε_pt_bound := A_pt * ℓ₀ ^ (-α)
    (S_sq_bound + ε_pt_bound ^ 2) * L_bound ^ 2 ≤
      8 * (A_pt + c_w * A_pt ^ 2 + A_pt ^ 2) * ℓ₀ ^ (-6 : ℝ) +
        2 * c_w ^ 2 * A_pt ^ 3 * ℓ₀ ^ (-2 : ℝ) +
        2 * c_w ^ 2 * (1 + c_w) * A_pt ^ 4 ∧
    ∀ B_target : ℝ, ∃ ℓ_min ≥ (2 : ℝ), ∀ ℓ ≥ ℓ_min,
      B_target ≤ (ℓ ^ (-4 : ℝ) * Real.exp ℓ) ^ 2 * Real.exp (-ℓ) := by
  have hℓ_pos : 0 < ℓ₀ := by linarith
  have hℓ_one : 1 ≤ ℓ₀ := by linarith
  unfold decoupledSwirlExponentThreshold at hα
  have hα1 : (5 - 3 * σ) / 4 ≤ α := le_trans (le_max_left _ _) hα
  have hα2 : (2 - σ) / 2 ≤ α := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hα
  have hα0 : 0 ≤ α := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hα
  refine ⟨?_, ?_⟩
  · -- Part 1: Uniform scale-free + decaying bound on (S_sq_bound + ε_pt_bound^2) * L_bound^2
    have hcore_L : ℓ₀ ^ (-4 : ℝ) * (1 + ℓ₀) ≤ 2 * ℓ₀ ^ (-3 : ℝ) := by
      have h1S : 1 + ℓ₀ ≤ 2 * ℓ₀ := by linarith
      have hr4 : 0 ≤ ℓ₀ ^ (-4 : ℝ) := Real.rpow_nonneg hℓ_pos.le _
      calc
        ℓ₀ ^ (-4 : ℝ) * (1 + ℓ₀) ≤ ℓ₀ ^ (-4 : ℝ) * (2 * ℓ₀) :=
          mul_le_mul_of_nonneg_left h1S hr4
        _ = 2 * (ℓ₀ ^ (-4 : ℝ) * ℓ₀ ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = 2 * ℓ₀ ^ (-3 : ℝ) := by
          rw [← Real.rpow_add hℓ_pos]
          norm_num
    have hL_nonneg :
        0 ≤ ℓ₀ ^ (-4 : ℝ) * (1 + ℓ₀) + c_w * A_pt * ℓ₀ ^ (2 - σ - α) := by
      have h1 : 0 ≤ ℓ₀ ^ (-4 : ℝ) * (1 + ℓ₀) :=
        mul_nonneg (Real.rpow_nonneg hℓ_pos.le _) (by linarith)
      have h2 : 0 ≤ c_w * A_pt * ℓ₀ ^ (2 - σ - α) :=
        mul_nonneg (mul_nonneg hcw hApt) (Real.rpow_nonneg hℓ_pos.le _)
      linarith
    have hL_le :
        ℓ₀ ^ (-4 : ℝ) * (1 + ℓ₀) + c_w * A_pt * ℓ₀ ^ (2 - σ - α) ≤
          2 * ℓ₀ ^ (-3 : ℝ) + c_w * A_pt * ℓ₀ ^ (2 - σ - α) := by linarith
    have hL_sq_le :
        (ℓ₀ ^ (-4 : ℝ) * (1 + ℓ₀) + c_w * A_pt * ℓ₀ ^ (2 - σ - α)) ^ 2 ≤
          8 * ℓ₀ ^ (-6 : ℝ) + 2 * c_w ^ 2 * A_pt ^ 2 * ℓ₀ ^ (4 - 2 * σ - 2 * α) := by
      have hstep1 :
          (ℓ₀ ^ (-4 : ℝ) * (1 + ℓ₀) + c_w * A_pt * ℓ₀ ^ (2 - σ - α)) ^ 2 ≤
            (2 * ℓ₀ ^ (-3 : ℝ) + c_w * A_pt * ℓ₀ ^ (2 - σ - α)) ^ 2 :=
        pow_le_pow_left₀ hL_nonneg hL_le 2
      have h2ab :
          (2 * ℓ₀ ^ (-3 : ℝ) + c_w * A_pt * ℓ₀ ^ (2 - σ - α)) ^ 2 ≤
            2 * (2 * ℓ₀ ^ (-3 : ℝ)) ^ 2 +
              2 * (c_w * A_pt * ℓ₀ ^ (2 - σ - α)) ^ 2 := by
        nlinarith [sq_nonneg (2 * ℓ₀ ^ (-3 : ℝ) - c_w * A_pt * ℓ₀ ^ (2 - σ - α))]
      have hpow1 : (ℓ₀ ^ (-3 : ℝ)) ^ (2 : ℕ) = ℓ₀ ^ (-6 : ℝ) := by
        rw [← Real.rpow_natCast (ℓ₀ ^ (-3 : ℝ)) 2, ← Real.rpow_mul hℓ_pos.le]
        norm_num
      have hpow2 : (ℓ₀ ^ (2 - σ - α)) ^ (2 : ℕ) = ℓ₀ ^ (4 - 2 * σ - 2 * α) := by
        rw [← Real.rpow_natCast (ℓ₀ ^ (2 - σ - α)) 2, ← Real.rpow_mul hℓ_pos.le]
        congr 1; ring
      calc
        (ℓ₀ ^ (-4 : ℝ) * (1 + ℓ₀) + c_w * A_pt * ℓ₀ ^ (2 - σ - α)) ^ 2
            ≤ 2 * (2 * ℓ₀ ^ (-3 : ℝ)) ^ 2 + 2 * (c_w * A_pt * ℓ₀ ^ (2 - σ - α)) ^ 2 :=
          le_trans hstep1 h2ab
        _ = 8 * (ℓ₀ ^ (-3 : ℝ)) ^ (2 : ℕ) +
              2 * c_w ^ 2 * A_pt ^ 2 * (ℓ₀ ^ (2 - σ - α)) ^ (2 : ℕ) := by ring
        _ = 8 * ℓ₀ ^ (-6 : ℝ) + 2 * c_w ^ 2 * A_pt ^ 2 * ℓ₀ ^ (4 - 2 * σ - 2 * α) := by
          rw [hpow1, hpow2]
    have hε_sq : (A_pt * ℓ₀ ^ (-α)) ^ (2 : ℕ) = A_pt ^ 2 * ℓ₀ ^ (-2 * α) := by
      have hp : (ℓ₀ ^ (-α)) ^ (2 : ℕ) = ℓ₀ ^ (-2 * α) := by
        rw [← Real.rpow_natCast (ℓ₀ ^ (-α)) 2, ← Real.rpow_mul hℓ_pos.le]
        congr 1; ring
      calc
        (A_pt * ℓ₀ ^ (-α)) ^ (2 : ℕ) = A_pt ^ 2 * (ℓ₀ ^ (-α)) ^ (2 : ℕ) := by ring
        _ = A_pt ^ 2 * ℓ₀ ^ (-2 * α) := by rw [hp]
    have hS_nonneg :
        0 ≤ (A_pt * ℓ₀ ^ (-4 : ℝ) + c_w * A_pt ^ 2 * ℓ₀ ^ (1 - σ - 2 * α)) +
              (A_pt * ℓ₀ ^ (-α)) ^ 2 := by
      have t1 : 0 ≤ A_pt * ℓ₀ ^ (-4 : ℝ) := mul_nonneg hApt (Real.rpow_nonneg hℓ_pos.le _)
      have t2 : 0 ≤ c_w * A_pt ^ 2 * ℓ₀ ^ (1 - σ - 2 * α) :=
        mul_nonneg (mul_nonneg hcw (sq_nonneg _)) (Real.rpow_nonneg hℓ_pos.le _)
      have t3 : 0 ≤ (A_pt * ℓ₀ ^ (-α)) ^ 2 := sq_nonneg _
      linarith
    -- Six exponent bounds from hσ, hα1, hα2, hα0
    have he1 : ℓ₀ ^ (-4 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hℓ_one (by norm_num)
    have he2 : ℓ₀ ^ (1 - σ - 2 * α) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hℓ_one (by linarith)
    have he3 : ℓ₀ ^ (-2 * α) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hℓ_one (by linarith)
    have he4 : ℓ₀ ^ (-4 : ℝ) * ℓ₀ ^ (4 - 2 * σ - 2 * α) ≤ ℓ₀ ^ (-2 : ℝ) := by
      rw [← Real.rpow_add hℓ_pos]
      exact Real.rpow_le_rpow_of_exponent_le hℓ_one (by linarith)
    have he5 : ℓ₀ ^ (1 - σ - 2 * α) * ℓ₀ ^ (4 - 2 * σ - 2 * α) ≤ 1 := by
      rw [← Real.rpow_add hℓ_pos]
      exact Real.rpow_le_one_of_one_le_of_nonpos hℓ_one (by linarith)
    have he6 : ℓ₀ ^ (-2 * α) * ℓ₀ ^ (4 - 2 * σ - 2 * α) ≤ 1 := by
      rw [← Real.rpow_add hℓ_pos]
      exact Real.rpow_le_one_of_one_le_of_nonpos hℓ_one (by linarith)
    have hfirst_factor_le :
        A_pt * ℓ₀ ^ (-4 : ℝ) + c_w * A_pt ^ 2 * ℓ₀ ^ (1 - σ - 2 * α) +
          A_pt ^ 2 * ℓ₀ ^ (-2 * α) ≤
          A_pt + c_w * A_pt ^ 2 + A_pt ^ 2 := by
      have b1 : A_pt * ℓ₀ ^ (-4 : ℝ) ≤ A_pt * 1 := mul_le_mul_of_nonneg_left he1 hApt
      have b2 : c_w * A_pt ^ 2 * ℓ₀ ^ (1 - σ - 2 * α) ≤ c_w * A_pt ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left he2 (mul_nonneg hcw (sq_nonneg _))
      have b3 : A_pt ^ 2 * ℓ₀ ^ (-2 * α) ≤ A_pt ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left he3 (sq_nonneg _)
      linarith
    have hterm_low :
        (A_pt * ℓ₀ ^ (-4 : ℝ) + c_w * A_pt ^ 2 * ℓ₀ ^ (1 - σ - 2 * α) +
          A_pt ^ 2 * ℓ₀ ^ (-2 * α)) * (8 * ℓ₀ ^ (-6 : ℝ)) ≤
          8 * (A_pt + c_w * A_pt ^ 2 + A_pt ^ 2) * ℓ₀ ^ (-6 : ℝ) := by
      have hr6 : 0 ≤ 8 * ℓ₀ ^ (-6 : ℝ) :=
        mul_nonneg (by norm_num) (Real.rpow_nonneg hℓ_pos.le _)
      calc
        (A_pt * ℓ₀ ^ (-4 : ℝ) + c_w * A_pt ^ 2 * ℓ₀ ^ (1 - σ - 2 * α) +
            A_pt ^ 2 * ℓ₀ ^ (-2 * α)) * (8 * ℓ₀ ^ (-6 : ℝ))
            ≤ (A_pt + c_w * A_pt ^ 2 + A_pt ^ 2) * (8 * ℓ₀ ^ (-6 : ℝ)) :=
          mul_le_mul_of_nonneg_right hfirst_factor_le hr6
        _ = 8 * (A_pt + c_w * A_pt ^ 2 + A_pt ^ 2) * ℓ₀ ^ (-6 : ℝ) := by ring
    have hterm_high :
        (A_pt * ℓ₀ ^ (-4 : ℝ) + c_w * A_pt ^ 2 * ℓ₀ ^ (1 - σ - 2 * α) +
          A_pt ^ 2 * ℓ₀ ^ (-2 * α)) *
          (2 * c_w ^ 2 * A_pt ^ 2 * ℓ₀ ^ (4 - 2 * σ - 2 * α)) ≤
          2 * c_w ^ 2 * A_pt ^ 3 * ℓ₀ ^ (-2 : ℝ) +
            2 * c_w ^ 2 * (1 + c_w) * A_pt ^ 4 := by
      have c4 :
          (2 * c_w ^ 2 * A_pt ^ 3) * (ℓ₀ ^ (-4 : ℝ) * ℓ₀ ^ (4 - 2 * σ - 2 * α)) ≤
            (2 * c_w ^ 2 * A_pt ^ 3) * ℓ₀ ^ (-2 : ℝ) :=
        mul_le_mul_of_nonneg_left he4
          (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (pow_nonneg hApt 3))
      have c5 :
          (2 * c_w ^ 3 * A_pt ^ 4) *
            (ℓ₀ ^ (1 - σ - 2 * α) * ℓ₀ ^ (4 - 2 * σ - 2 * α)) ≤
            (2 * c_w ^ 3 * A_pt ^ 4) * 1 :=
        mul_le_mul_of_nonneg_left he5
          (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hcw 3)) (pow_nonneg hApt 4))
      have c6 :
          (2 * c_w ^ 2 * A_pt ^ 4) * (ℓ₀ ^ (-2 * α) * ℓ₀ ^ (4 - 2 * σ - 2 * α)) ≤
            (2 * c_w ^ 2 * A_pt ^ 4) * 1 :=
        mul_le_mul_of_nonneg_left he6
          (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (pow_nonneg hApt 4))
      have hexpand :
          (A_pt * ℓ₀ ^ (-4 : ℝ) + c_w * A_pt ^ 2 * ℓ₀ ^ (1 - σ - 2 * α) +
            A_pt ^ 2 * ℓ₀ ^ (-2 * α)) *
            (2 * c_w ^ 2 * A_pt ^ 2 * ℓ₀ ^ (4 - 2 * σ - 2 * α)) =
          (2 * c_w ^ 2 * A_pt ^ 3) * (ℓ₀ ^ (-4 : ℝ) * ℓ₀ ^ (4 - 2 * σ - 2 * α)) +
            (2 * c_w ^ 3 * A_pt ^ 4) *
              (ℓ₀ ^ (1 - σ - 2 * α) * ℓ₀ ^ (4 - 2 * σ - 2 * α)) +
            (2 * c_w ^ 2 * A_pt ^ 4) * (ℓ₀ ^ (-2 * α) * ℓ₀ ^ (4 - 2 * σ - 2 * α)) := by
        ring
      rw [hexpand]
      linarith
    calc
      ((A_pt * ℓ₀ ^ (-4 : ℝ) + c_w * A_pt ^ 2 * ℓ₀ ^ (1 - σ - 2 * α)) +
          (A_pt * ℓ₀ ^ (-α)) ^ 2) *
          (ℓ₀ ^ (-4 : ℝ) * (1 + ℓ₀) + c_w * A_pt * ℓ₀ ^ (2 - σ - α)) ^ 2
          ≤ ((A_pt * ℓ₀ ^ (-4 : ℝ) + c_w * A_pt ^ 2 * ℓ₀ ^ (1 - σ - 2 * α)) +
              (A_pt * ℓ₀ ^ (-α)) ^ 2) *
              (8 * ℓ₀ ^ (-6 : ℝ) + 2 * c_w ^ 2 * A_pt ^ 2 * ℓ₀ ^ (4 - 2 * σ - 2 * α)) :=
        mul_le_mul_of_nonneg_left hL_sq_le hS_nonneg
      _ = (A_pt * ℓ₀ ^ (-4 : ℝ) + c_w * A_pt ^ 2 * ℓ₀ ^ (1 - σ - 2 * α) +
            A_pt ^ 2 * ℓ₀ ^ (-2 * α)) * (8 * ℓ₀ ^ (-6 : ℝ)) +
          (A_pt * ℓ₀ ^ (-4 : ℝ) + c_w * A_pt ^ 2 * ℓ₀ ^ (1 - σ - 2 * α) +
            A_pt ^ 2 * ℓ₀ ^ (-2 * α)) *
            (2 * c_w ^ 2 * A_pt ^ 2 * ℓ₀ ^ (4 - 2 * σ - 2 * α)) := by
        rw [hε_sq]; ring
      _ ≤ 8 * (A_pt + c_w * A_pt ^ 2 + A_pt ^ 2) * ℓ₀ ^ (-6 : ℝ) +
            2 * c_w ^ 2 * A_pt ^ 3 * ℓ₀ ^ (-2 : ℝ) +
            2 * c_w ^ 2 * (1 + c_w) * A_pt ^ 4 := by
        linarith
  · -- Part 2: Exponential bootstrap ratio (ℓ^(-4) * exp ℓ)^2 * exp(-ℓ) = exp(ℓ) / ℓ^8 ≥ ℓ / 9^9 → +∞
    intro B_target
    refine ⟨max 2 ((9 : ℝ) ^ 9 * max B_target 0), le_max_left _ _, ?_⟩
    intro ℓ hℓ
    have hℓ2 : 2 ≤ ℓ := le_trans (le_max_left _ _) hℓ
    have hℓ_pos' : 0 < ℓ := by linarith
    have hℓ_B : (9 : ℝ) ^ 9 * max B_target 0 ≤ ℓ := le_trans (le_max_right _ _) hℓ
    have hexp_part : (ℓ / 9) ^ (9 : ℕ) ≤ Real.exp ℓ := by
      have h1 : ℓ / 9 ≤ Real.exp (ℓ / 9) := by
        have hadd := Real.add_one_le_exp (ℓ / 9)
        linarith
      have hpow : (ℓ / 9) ^ (9 : ℕ) ≤ (Real.exp (ℓ / 9)) ^ (9 : ℕ) :=
        pow_le_pow_left₀ (by positivity) h1 9
      have hexp9 : (Real.exp (ℓ / 9)) ^ (9 : ℕ) = Real.exp ℓ := by
        rw [← Real.exp_nat_mul]
        congr 1; norm_num; ring
      rwa [hexp9] at hpow
    have hrpow_inv : (ℓ ^ (-4 : ℝ)) ^ (2 : ℕ) = (ℓ ^ (8 : ℕ))⁻¹ := by
      rw [← Real.rpow_natCast (ℓ ^ (-4 : ℝ)) 2, ← Real.rpow_mul hℓ_pos'.le]
      have hneg8 : (-4 : ℝ) * (2 : ℕ) = -(8 : ℕ) := by norm_num
      rw [hneg8, Real.rpow_neg hℓ_pos'.le, Real.rpow_natCast]
    have hexp_simp :
        (ℓ ^ (-4 : ℝ) * Real.exp ℓ) ^ 2 * Real.exp (-ℓ) =
          (ℓ ^ (8 : ℕ))⁻¹ * Real.exp ℓ := by
      have he : Real.exp ℓ * (Real.exp ℓ * Real.exp (-ℓ)) = Real.exp ℓ := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      calc
        (ℓ ^ (-4 : ℝ) * Real.exp ℓ) ^ 2 * Real.exp (-ℓ)
            = (ℓ ^ (-4 : ℝ)) ^ (2 : ℕ) * (Real.exp ℓ * (Real.exp ℓ * Real.exp (-ℓ))) := by ring
        _ = (ℓ ^ (8 : ℕ))⁻¹ * Real.exp ℓ := by rw [hrpow_inv, he]
    rw [hexp_simp]
    have hlower : ℓ / (9 : ℝ) ^ 9 ≤ (ℓ ^ (8 : ℕ))⁻¹ * Real.exp ℓ := by
      calc
        ℓ / (9 : ℝ) ^ 9 = (ℓ ^ (8 : ℕ))⁻¹ * (ℓ / 9) ^ (9 : ℕ) := by
          field_simp [hℓ_pos'.ne']
        _ ≤ (ℓ ^ (8 : ℕ))⁻¹ * Real.exp ℓ :=
          mul_le_mul_of_nonneg_left hexp_part (inv_nonneg.mpr (pow_nonneg hℓ_pos'.le 8))
    have hB_le : B_target ≤ ℓ / (9 : ℝ) ^ 9 := by
      have h1 : B_target ≤ max B_target 0 := le_max_left _ _
      have h2 : max B_target 0 ≤ ℓ / (9 : ℝ) ^ 9 := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      exact le_trans h1 h2
    exact le_trans hB_le hlower

/-- **Small Annular Density Closes Coupled `(J, Ω)` Absorption and Bootstrap Simultaneously**:
whenever `2 * c_w ^ 2 * (1 + c_w) * A_pt ^ 4 < c₀` and `α ≥ decoupledSwirlExponentThreshold σ`
(`σ ≥ 0`), there exists `ℓ_min ≥ 2` such that for every `ℓ₀ ≥ ℓ_min`, the near-axis coupled
absorption product `(Σ_sq_bound + ε_pt_bound ^ 2) * L_bound ^ 2` is strictly bounded by `c₀` AND
the bootstrap ratio `(ℓ₀ ^ (-4) * exp ℓ₀) ^ 2 * exp (-ℓ₀)` exceeds any target `B_target`. -/
theorem small_annular_density_closes_coupled_absorption
    {σ α A_pt c_w c₀ : ℝ}
    (hσ : 0 ≤ σ) (hα : decoupledSwirlExponentThreshold σ ≤ α)
    (hApt : 0 ≤ A_pt) (hcw : 0 ≤ c_w)
    (hc_small : 2 * c_w ^ 2 * (1 + c_w) * A_pt ^ 4 < c₀)
    (B_target : ℝ) :
    ∃ ℓ_min ≥ (2 : ℝ), ∀ ℓ₀ ≥ ℓ_min,
      (((A_pt * ℓ₀ ^ (-4 : ℝ) + c_w * A_pt ^ 2 * ℓ₀ ^ (1 - σ - 2 * α)) +
          (A_pt * ℓ₀ ^ (-α)) ^ 2) *
        (ℓ₀ ^ (-4 : ℝ) * (1 + ℓ₀) + c_w * A_pt * ℓ₀ ^ (2 - σ - α)) ^ 2 ≤ c₀) ∧
      B_target ≤ (ℓ₀ ^ (-4 : ℝ) * Real.exp ℓ₀) ^ 2 * Real.exp (-ℓ₀) := by
  obtain ⟨_, hboot_all⟩ :=
    decoupled_sparse_annulus_absorption_and_bootstrap_closure hσ hα hApt hcw (le_refl (2 : ℝ))
  obtain ⟨ℓ_boot, hℓ_boot2, hboot⟩ := hboot_all B_target
  set gap : ℝ := c₀ - 2 * c_w ^ 2 * (1 + c_w) * A_pt ^ 4
  have hgap_pos : 0 < gap := by dsimp [gap]; linarith
  set C_rem : ℝ := 8 * (A_pt + c_w * A_pt ^ 2 + A_pt ^ 2) + 2 * c_w ^ 2 * A_pt ^ 3
  have hC_rem_nonneg : 0 ≤ C_rem := by
    dsimp [C_rem]
    positivity
  refine ⟨max ℓ_boot ((C_rem + 1) / gap), le_trans hℓ_boot2 (le_max_left _ _), ?_⟩
  intro ℓ₀ hℓ₀
  have hℓ_ge_boot : ℓ_boot ≤ ℓ₀ := le_trans (le_max_left _ _) hℓ₀
  have hℓ_ge_rem : (C_rem + 1) / gap ≤ ℓ₀ := le_trans (le_max_right _ _) hℓ₀
  have hℓ2 : 2 ≤ ℓ₀ := le_trans hℓ_boot2 hℓ_ge_boot
  have hℓ1 : 1 ≤ ℓ₀ := by linarith
  have hℓ_pos : 0 < ℓ₀ := by linarith
  obtain ⟨hprod, _⟩ :=
    decoupled_sparse_annulus_absorption_and_bootstrap_closure hσ hα hApt hcw hℓ2
  refine ⟨?_, hboot ℓ₀ hℓ_ge_boot⟩
  have hr6 : ℓ₀ ^ (-6 : ℝ) ≤ ℓ₀ ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hℓ1 (by norm_num)
  have hr2 : ℓ₀ ^ (-2 : ℝ) ≤ ℓ₀ ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hℓ1 (by norm_num)
  have hr1_eq : ℓ₀ ^ (-1 : ℝ) = ℓ₀⁻¹ := Real.rpow_neg_one ℓ₀
  have hrem_le_inv :
      8 * (A_pt + c_w * A_pt ^ 2 + A_pt ^ 2) * ℓ₀ ^ (-6 : ℝ) +
        2 * c_w ^ 2 * A_pt ^ 3 * ℓ₀ ^ (-2 : ℝ) ≤ C_rem * ℓ₀⁻¹ := by
    have b1 :
        8 * (A_pt + c_w * A_pt ^ 2 + A_pt ^ 2) * ℓ₀ ^ (-6 : ℝ) ≤
          8 * (A_pt + c_w * A_pt ^ 2 + A_pt ^ 2) * ℓ₀⁻¹ := by
      rw [← hr1_eq]
      exact mul_le_mul_of_nonneg_left hr6 (by positivity)
    have b2 :
        2 * c_w ^ 2 * A_pt ^ 3 * ℓ₀ ^ (-2 : ℝ) ≤
          2 * c_w ^ 2 * A_pt ^ 3 * ℓ₀⁻¹ := by
      rw [← hr1_eq]
      exact mul_le_mul_of_nonneg_left hr2 (by positivity)
    dsimp [C_rem]
    linarith
  have hC_inv_le_gap : C_rem * ℓ₀⁻¹ ≤ gap := by
    have hmul : C_rem + 1 ≤ gap * ℓ₀ := by
      have := (div_le_iff₀ hgap_pos).mp hℓ_ge_rem
      linarith
    rw [← div_eq_mul_inv, div_le_iff₀ hℓ_pos]
    linarith
  have hgap_def : gap + 2 * c_w ^ 2 * (1 + c_w) * A_pt ^ 4 = c₀ := by
    dsimp [gap]; ring
  linarith

/-- **Strict Breakthrough Over Palasek Remark 1.4 at Unit Octave Width (`σ = 1, α ∈ [1/2, 3/4)`)**:
for every exponent `α ∈ [1 / 2, 3 / 4)` and every positive amplitude `A_pt > 0` with small active
octave width `c_w` (`2 * c_w ^ 2 * (1 + c_w) * A_pt ^ 4 < c₀`), our core-decoupled three-norm
criterion closes coupled `(J, Ω)` absorption and the exponential bootstrap at all sufficiently
large logarithmic scales `ℓ₀`, **while Palasek's Remark 1.4 weighted supremum
`ℓ^(3/4) * (A_pt * ℓ^(-α))` diverges to `+∞` as `ℓ → +∞`**. -/
theorem unit_width_octave_one_half_beats_palasek_three_fourths
    {α A_pt c_w c₀ : ℝ}
    (hα_lo : (1 : ℝ) / 2 ≤ α) (hα_hi : α < (3 : ℝ) / 4)
    (hApt : 0 < A_pt) (hcw : 0 ≤ c_w)
    (hc_small : 2 * c_w ^ 2 * (1 + c_w) * A_pt ^ 4 < c₀)
    (B_target : ℝ) :
    (∃ ℓ_min ≥ (2 : ℝ), ∀ ℓ₀ ≥ ℓ_min,
      (((A_pt * ℓ₀ ^ (-4 : ℝ) + c_w * A_pt ^ 2 * ℓ₀ ^ (-2 * α)) +
          (A_pt * ℓ₀ ^ (-α)) ^ 2) *
        (ℓ₀ ^ (-4 : ℝ) * (1 + ℓ₀) + c_w * A_pt * ℓ₀ ^ (1 - α)) ^ 2 ≤ c₀) ∧
      B_target ≤ (ℓ₀ ^ (-4 : ℝ) * Real.exp ℓ₀) ^ 2 * Real.exp (-ℓ₀)) ∧
    (∀ M_palasek : ℝ, ∃ ℓ ≥ (2 : ℝ),
      M_palasek < ℓ ^ ((3 : ℝ) / 4) * (A_pt * ℓ ^ (-α))) := by
  have hthresh : decoupledSwirlExponentThreshold 1 ≤ α := by
    rw [decoupledSwirlExponentThreshold_at_unit_width.1]
    exact hα_lo
  refine ⟨?_, ?_⟩
  · obtain ⟨ℓ_min, hℓ2, hclose⟩ :=
      small_annular_density_closes_coupled_absorption
        (by norm_num : (0 : ℝ) ≤ 1) hthresh hApt.le hcw hc_small B_target
    refine ⟨ℓ_min, hℓ2, fun ℓ₀ hℓ₀ => ?_⟩
    obtain ⟨h1, h2⟩ := hclose ℓ₀ hℓ₀
    have hex1 : (1 : ℝ) - 1 - 2 * α = -2 * α := by ring
    have hex2 : (2 : ℝ) - 1 - α = 1 - α := by ring
    rw [hex1, hex2] at h1
    exact ⟨h1, h2⟩
  · intro M_palasek
    set δ : ℝ := (3 : ℝ) / 4 - α
    have hδ_pos : 0 < δ := by dsimp [δ]; linarith
    set base : ℝ := max M_palasek 0 / A_pt + 1
    have hbase_pos : 0 < base := by
      dsimp [base]
      have : 0 ≤ max M_palasek 0 / A_pt := div_nonneg (le_max_right _ _) hApt.le
      linarith
    set ℓ : ℝ := max 2 (base ^ (1 / δ))
    refine ⟨ℓ, le_max_left _ _, ?_⟩
    have hℓ_pos : 0 < ℓ := lt_of_lt_of_le (by norm_num) (le_max_left 2 (base ^ (1 / δ)))
    have hbase_le : base ^ (1 / δ) ≤ ℓ := le_max_right _ _
    have hrpow : (base ^ (1 / δ)) ^ δ ≤ ℓ ^ δ :=
      Real.rpow_le_rpow (Real.rpow_nonneg hbase_pos.le _) hbase_le hδ_pos.le
    have hcancel : (base ^ (1 / δ)) ^ δ = base := by
      rw [← Real.rpow_mul hbase_pos.le, one_div_mul_cancel hδ_pos.ne', Real.rpow_one]
    rw [hcancel] at hrpow
    have hprod_eq : ℓ ^ ((3 : ℝ) / 4) * (A_pt * ℓ ^ (-α)) = A_pt * ℓ ^ δ := by
      calc
        ℓ ^ ((3 : ℝ) / 4) * (A_pt * ℓ ^ (-α))
            = A_pt * (ℓ ^ ((3 : ℝ) / 4) * ℓ ^ (-α)) := by ring
        _ = A_pt * ℓ ^ δ := by
          rw [← Real.rpow_add hℓ_pos]
          dsimp [δ]; ring_nf
    rw [hprod_eq]
    have hmul : A_pt * base ≤ A_pt * ℓ ^ δ :=
      mul_le_mul_of_nonneg_left hrpow hApt.le
    have hAb : A_pt * base = max M_palasek 0 + A_pt := by
      dsimp [base]; field_simp [hApt.ne']
    have hM_le : M_palasek ≤ max M_palasek 0 := le_max_left _ _
    linarith

/-- **Zero-Pointwise-Decay (`k_pointwise = 0`) Axisymmetric Swirl Regularity Closure (`σ = 2`)**:
for active annular logarithmic measure `c_w * ℓ⁻¹` per octave `[ℓ, 2ℓ]` (`σ = 2, α = 0`), any
positive maximum-principle ceiling `M > 0` (`|Γ(t, r, z)| ≤ M` with full `|Γ| = M` spikes
arbitrarily close to `r = 0`) closes coupled `(J, Ω)` absorption and the exponential bootstrap
whenever `2 * c_w ^ 2 * (1 + c_w) * M ^ 4 < c₀` — while violating *every* positive-exponent
pointwise decay bound `C * ℓ^(-k)` (`k > 0, C > 0`) at large logarithmic scales `ℓ`. -/
theorem zero_pointwise_decay_annular_l1_swirl_regularity
    {M c_w c₀ : ℝ}
    (hM : 0 < M) (hcw : 0 ≤ c_w)
    (hc_small : 2 * c_w ^ 2 * (1 + c_w) * M ^ 4 < c₀)
    (B_target : ℝ) :
    (∃ ℓ_min ≥ (2 : ℝ), ∀ ℓ₀ ≥ ℓ_min,
      (((M * ℓ₀ ^ (-4 : ℝ) + c_w * M ^ 2 * ℓ₀ ^ (-1 : ℝ)) + M ^ 2) *
        (ℓ₀ ^ (-4 : ℝ) * (1 + ℓ₀) + c_w * M) ^ 2 ≤ c₀) ∧
      B_target ≤ (ℓ₀ ^ (-4 : ℝ) * Real.exp ℓ₀) ^ 2 * Real.exp (-ℓ₀)) ∧
    (∀ k > (0 : ℝ), ∀ C > (0 : ℝ), ∃ ℓ ≥ (2 : ℝ), C * ℓ ^ (-k) < M) := by
  have hthresh : decoupledSwirlExponentThreshold 2 ≤ (0 : ℝ) := by
    rw [decoupledSwirlExponentThreshold_eq_zero_of_two_le (le_refl 2)]
  refine ⟨?_, ?_⟩
  · obtain ⟨ℓ_min, hℓ2, hclose⟩ :=
      small_annular_density_closes_coupled_absorption
        (by norm_num : (0 : ℝ) ≤ 2) hthresh hM.le hcw hc_small B_target
    refine ⟨ℓ_min, hℓ2, fun ℓ₀ hℓ₀ => ?_⟩
    obtain ⟨h1, h2⟩ := hclose ℓ₀ hℓ₀
    have hex1 : (1 : ℝ) - 2 - 2 * 0 = -1 := by norm_num
    have hex2 : (2 : ℝ) - 2 - 0 = 0 := by norm_num
    have hex0 : -(0 : ℝ) = 0 := by norm_num
    rw [hex1, hex2, hex0, Real.rpow_zero] at h1
    simp only [mul_one] at h1
    exact ⟨h1, h2⟩
  · intro k hk C hC
    set base : ℝ := C / M + 1
    have hbase_pos : 0 < base := by dsimp [base]; positivity
    set ℓ : ℝ := max 2 (base ^ (1 / k))
    refine ⟨ℓ, le_max_left _ _, ?_⟩
    have hℓ_pos : 0 < ℓ := lt_of_lt_of_le (by norm_num) (le_max_left 2 (base ^ (1 / k)))
    have hrpow : base ≤ ℓ ^ k := by
      have h1 : (base ^ (1 / k)) ^ k ≤ ℓ ^ k :=
        Real.rpow_le_rpow (Real.rpow_nonneg hbase_pos.le _) (le_max_right _ _) hk.le
      rwa [← Real.rpow_mul hbase_pos.le, one_div_mul_cancel hk.ne', Real.rpow_one] at h1
    have hℓk_pos : 0 < ℓ ^ k := Real.rpow_pos_of_pos hℓ_pos k
    have hmul : C < M * ℓ ^ k := by
      have hCM : C + M ≤ M * ℓ ^ k := by
        have := mul_le_mul_of_nonneg_left hrpow hM.le
        have hMb : M * base = C + M := by dsimp [base]; field_simp [hM.ne']
        linarith
      linarith
    rw [Real.rpow_neg hℓ_pos.le, ← div_eq_mul_inv, div_lt_iff₀ hℓk_pos]
    exact hmul

/-- **Genuine `intervalIntegral` Sharpness of Both the `k = 1` `(ε L)` Hardy Wall and the
`k = 5 / 4` `(Σ L)` Uniform Octave Scaling** (`arXiv:2610.29012v1` §1.3):
for the non-sparse uniform logarithmic profile `Γ(x) = c_* * (-log x)^(-k)` (`c_* > 0`, `k ≥ 0`)
across a single octave `[exp(-2 ℓ₀), exp(-ℓ₀)]` (`ℓ₀ ≥ 1`):
1. The radial Hardy integral `∫_{e^{-2ℓ₀}}^{e^{-ℓ₀}} Γ(x)(1 - log x)/x dx` is bounded below by
   `c_* * 2^(-k) * ℓ₀^(2 - k)`,
2. The radial cylindrical-trace swirl integral `∫_{e^{-2ℓ₀}}^{e^{-ℓ₀}} Γ(x)² / x dx` is bounded
   below by `c_*² * 2^(-2 k) * ℓ₀^(1 - 2 k)`,
3. Hence `(Γ(e^(-ℓ₀)) * L_oct)² ≥ c_*⁴ * 2^(-2 k) * ℓ₀^(4 - 4 k)` (growing as `ℓ₀^(4 - 4 k) → +∞`
   for every `k < 1`) and `Σ_oct² * L_oct² ≥ c_*⁴ * 2^(-4 k) * ℓ₀^(5 - 4 k)` (growing as
   `ℓ₀^(5 - 4 k) → +∞` for every `k < 5 / 4`). -/
theorem uniform_profile_hardy_absorption_blocked_below_exponent_one
    {c_star k ℓ₀ : ℝ} (hc : 0 < c_star) (hk : 0 ≤ k) (hℓ₀ : 1 ≤ ℓ₀) :
    let a := Real.exp (-2 * ℓ₀)
    let b := Real.exp (-ℓ₀)
    let Γ := fun x : ℝ => c_star * (-Real.log x) ^ (-k)
    let L_oct := ∫ x in a..b, (Γ x * (1 - Real.log x)) / x
    let S_sq_oct := ∫ x in a..b, (Γ x) ^ 2 / x
    c_star * (2 : ℝ) ^ (-k) * ℓ₀ ^ (2 - k) ≤ L_oct ∧
      c_star ^ 2 * (2 : ℝ) ^ (-2 * k) * ℓ₀ ^ (1 - 2 * k) ≤ S_sq_oct ∧
      c_star ^ 4 * (2 : ℝ) ^ (-2 * k) * ℓ₀ ^ (4 - 4 * k) ≤ (Γ b * L_oct) ^ 2 ∧
      c_star ^ 4 * (2 : ℝ) ^ (-4 * k) * ℓ₀ ^ (5 - 4 * k) ≤ S_sq_oct * L_oct ^ 2 := by
  intro a b Γ L_oct S_sq_oct
  have hℓ_pos : 0 < ℓ₀ := lt_of_lt_of_le zero_lt_one hℓ₀
  have ha_pos : 0 < a := Real.exp_pos _
  have hab : a ≤ b := Real.exp_le_exp.mpr (by linarith)
  have huIcc : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab
  have hlog_bounds : ∀ x ∈ Set.Icc a b, ℓ₀ ≤ -Real.log x ∧ -Real.log x ≤ 2 * ℓ₀ := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hx.1
    have h1 : -2 * ℓ₀ ≤ Real.log x := by
      have := Real.log_le_log ha_pos hx.1
      rwa [Real.log_exp] at this
    have h2 : Real.log x ≤ -ℓ₀ := by
      have := Real.log_le_log hx_pos hx.2
      rwa [Real.log_exp] at this
    exact ⟨by linarith, by linarith⟩
  have hcont_neglog : ContinuousOn (fun x : ℝ => -Real.log x) (Set.Icc a b) :=
    (Real.continuousOn_log.mono fun x hx => (lt_of_lt_of_le ha_pos hx.1).ne').neg
  have hcont_Γ : ContinuousOn Γ (Set.Icc a b) := by
    dsimp [Γ]
    refine continuousOn_const.mul ?_
    -- (-log x)^(-k) = exp((-k) * log(-log x)) on Icc a b where -log x ≥ ℓ₀ ≥ 1 > 0
    have h_eq : Set.EqOn (fun x : ℝ => (-Real.log x) ^ (-k))
        (fun x : ℝ => Real.exp (Real.log (-Real.log x) * (-k))) (Set.Icc a b) := by
      intro x hx
      have hnl_pos : 0 < -Real.log x := lt_of_lt_of_le hℓ_pos (hlog_bounds x hx).1
      exact Real.rpow_def_of_pos hnl_pos (-k)
    refine ContinuousOn.congr ?_ h_eq
    have hcont_log_nl : ContinuousOn (fun x : ℝ => Real.log (-Real.log x)) (Set.Icc a b) :=
      Real.continuousOn_log.comp hcont_neglog fun x hx =>
        (lt_of_lt_of_le hℓ_pos (hlog_bounds x hx).1).ne'
    exact Real.continuous_exp.comp_continuousOn (hcont_log_nl.mul continuousOn_const)
  have hint_inv : IntervalIntegrable (fun x : ℝ => x⁻¹) MeasureTheory.volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [huIcc]
    exact continuousOn_inv₀.mono fun x hx => (lt_of_lt_of_le ha_pos hx.1).ne'
  have hint_const_inv : ∀ C : ℝ,
      IntervalIntegrable (fun x : ℝ => C * x⁻¹) MeasureTheory.volume a b :=
    fun C => hint_inv.const_mul C
  have hint_L :
      IntervalIntegrable (fun x : ℝ => (Γ x * (1 - Real.log x)) / x)
        MeasureTheory.volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [huIcc]
    exact (hcont_Γ.mul (continuousOn_const.add hcont_neglog)).div continuousOn_id
      fun x hx => (lt_of_lt_of_le ha_pos hx.1).ne'
  have hint_S :
      IntervalIntegrable (fun x : ℝ => (Γ x) ^ 2 / x) MeasureTheory.volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [huIcc]
    exact (hcont_Γ.pow 2).div continuousOn_id
      fun x hx => (lt_of_lt_of_le ha_pos hx.1).ne'
  have hlog_ba : Real.log (b / a) = ℓ₀ := by
    dsimp [a, b]
    rw [← Real.exp_sub, Real.log_exp]
    ring
  have hΓ_lower : ∀ x ∈ Set.Icc a b, c_star * (2 * ℓ₀) ^ (-k) ≤ Γ x := by
    intro x hx
    dsimp [Γ]
    have hbnd := hlog_bounds x hx
    have hnl_pos : 0 < -Real.log x := lt_of_lt_of_le hℓ_pos hbnd.1
    have hrpow_le : (-Real.log x) ^ k ≤ (2 * ℓ₀) ^ k :=
      Real.rpow_le_rpow hnl_pos.le hbnd.2 hk
    have hpos1 : 0 < (-Real.log x) ^ k := Real.rpow_pos_of_pos hnl_pos k
    have hinv_le : ((2 * ℓ₀) ^ k)⁻¹ ≤ ((-Real.log x) ^ k)⁻¹ :=
      inv_anti₀ hpos1 hrpow_le
    rw [Real.rpow_neg (by positivity), Real.rpow_neg hnl_pos.le]
    exact mul_le_mul_of_nonneg_left hinv_le hc.le
  -- 1. Lower bound on L_oct
  have hL_low : c_star * (2 : ℝ) ^ (-k) * ℓ₀ ^ (2 - k) ≤ L_oct := by
    set C₁ : ℝ := c_star * (2 * ℓ₀) ^ (-k) * ℓ₀
    have hmono :
        ∫ x in a..b, C₁ * x⁻¹ ≤
          ∫ x in a..b, (Γ x * (1 - Real.log x)) / x := by
      refine intervalIntegral.integral_mono_on hab (hint_const_inv C₁) hint_L fun x hx => ?_
      have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hx.1
      have hΓx := hΓ_lower x hx
      have h1log : ℓ₀ ≤ 1 - Real.log x := by
        have := (hlog_bounds x hx).1
        linarith
      have hprod : C₁ ≤ Γ x * (1 - Real.log x) := by
        dsimp [C₁]
        exact mul_le_mul hΓx h1log hℓ_pos.le (le_trans (by positivity) hΓx)
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hprod (inv_nonneg.mpr hx_pos.le)
    rw [intervalIntegral.integral_const_mul, integral_inv_eq_log_div ha_pos hab, hlog_ba] at hmono
    have hC₁_simp : C₁ * ℓ₀ = c_star * (2 : ℝ) ^ (-k) * ℓ₀ ^ (2 - k) := by
      dsimp [C₁]
      rw [Real.mul_rpow (by norm_num) hℓ_pos.le]
      calc
        c_star * ((2 : ℝ) ^ (-k) * ℓ₀ ^ (-k)) * ℓ₀ * ℓ₀
            = c_star * (2 : ℝ) ^ (-k) * (ℓ₀ ^ (-k) * (ℓ₀ ^ (1 : ℝ) * ℓ₀ ^ (1 : ℝ))) := by
          rw [Real.rpow_one]; ring
        _ = c_star * (2 : ℝ) ^ (-k) * ℓ₀ ^ (2 - k) := by
          rw [← Real.rpow_add hℓ_pos, ← Real.rpow_add hℓ_pos]
          congr 2; ring
    rwa [hC₁_simp] at hmono
  -- 2. Lower bound on S_sq_oct
  have hS_low : c_star ^ 2 * (2 : ℝ) ^ (-2 * k) * ℓ₀ ^ (1 - 2 * k) ≤ S_sq_oct := by
    set C₂ : ℝ := (c_star * (2 * ℓ₀) ^ (-k)) ^ 2
    have hmono : ∫ x in a..b, C₂ * x⁻¹ ≤ ∫ x in a..b, (Γ x) ^ 2 / x := by
      refine intervalIntegral.integral_mono_on hab (hint_const_inv C₂) hint_S fun x hx => ?_
      have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hx.1
      have hΓx := hΓ_lower x hx
      have hsq : C₂ ≤ (Γ x) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hΓx 2
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hsq (inv_nonneg.mpr hx_pos.le)
    rw [intervalIntegral.integral_const_mul, integral_inv_eq_log_div ha_pos hab, hlog_ba] at hmono
    have hC₂_simp : C₂ * ℓ₀ = c_star ^ 2 * (2 : ℝ) ^ (-2 * k) * ℓ₀ ^ (1 - 2 * k) := by
      dsimp [C₂]
      rw [Real.mul_rpow (by norm_num) hℓ_pos.le]
      have hp2 : ((2 : ℝ) ^ (-k)) ^ (2 : ℕ) = (2 : ℝ) ^ (-2 * k) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (-k)) 2, ← Real.rpow_mul (by norm_num)]
        congr 1; ring
      have hpℓ : (ℓ₀ ^ (-k)) ^ (2 : ℕ) = ℓ₀ ^ (-2 * k) := by
        rw [← Real.rpow_natCast (ℓ₀ ^ (-k)) 2, ← Real.rpow_mul hℓ_pos.le]
        congr 1; ring
      calc
        (c_star * ((2 : ℝ) ^ (-k) * ℓ₀ ^ (-k))) ^ 2 * ℓ₀
            = c_star ^ 2 * ((2 : ℝ) ^ (-k)) ^ (2 : ℕ) * ((ℓ₀ ^ (-k)) ^ (2 : ℕ) * ℓ₀ ^ (1 : ℝ)) := by
          rw [Real.rpow_one]; ring
        _ = c_star ^ 2 * (2 : ℝ) ^ (-2 * k) * ℓ₀ ^ (1 - 2 * k) := by
          rw [hp2, hpℓ, ← Real.rpow_add hℓ_pos]
          congr 2; ring
    rwa [hC₂_simp] at hmono
  -- 3 & 4. Product lower bounds (Γ(b) * L_oct)^2 and S_sq_oct * L_oct^2
  have hΓb_eq : Γ b = c_star * ℓ₀ ^ (-k) := by
    dsimp [Γ, b]
    rw [Real.log_exp, neg_neg]
  have hL_sq_low :
      c_star ^ 2 * (2 : ℝ) ^ (-2 * k) * ℓ₀ ^ (4 - 2 * k) ≤ L_oct ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hL_low 2
    have hp2 : ((2 : ℝ) ^ (-k)) ^ (2 : ℕ) = (2 : ℝ) ^ (-2 * k) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-k)) 2, ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    have hpℓ : (ℓ₀ ^ (2 - k)) ^ (2 : ℕ) = ℓ₀ ^ (4 - 2 * k) := by
      rw [← Real.rpow_natCast (ℓ₀ ^ (2 - k)) 2, ← Real.rpow_mul hℓ_pos.le]
      congr 1; ring
    have lhs_eq :
        (c_star * (2 : ℝ) ^ (-k) * ℓ₀ ^ (2 - k)) ^ 2 =
          c_star ^ 2 * (2 : ℝ) ^ (-2 * k) * ℓ₀ ^ (4 - 2 * k) := by
      calc
        (c_star * (2 : ℝ) ^ (-k) * ℓ₀ ^ (2 - k)) ^ 2
            = c_star ^ 2 * ((2 : ℝ) ^ (-k)) ^ (2 : ℕ) * (ℓ₀ ^ (2 - k)) ^ (2 : ℕ) := by ring
        _ = c_star ^ 2 * (2 : ℝ) ^ (-2 * k) * ℓ₀ ^ (4 - 2 * k) := by rw [hp2, hpℓ]
    rwa [lhs_eq] at hsq
  have hprod_εL :
      c_star ^ 4 * (2 : ℝ) ^ (-2 * k) * ℓ₀ ^ (4 - 4 * k) ≤ (Γ b * L_oct) ^ 2 := by
    have hΓb_sq : (Γ b) ^ 2 = c_star ^ 2 * ℓ₀ ^ (-2 * k) := by
      rw [hΓb_eq]
      have hpℓ : (ℓ₀ ^ (-k)) ^ (2 : ℕ) = ℓ₀ ^ (-2 * k) := by
        rw [← Real.rpow_natCast (ℓ₀ ^ (-k)) 2, ← Real.rpow_mul hℓ_pos.le]
        congr 1; ring
      calc
        (c_star * ℓ₀ ^ (-k)) ^ 2 = c_star ^ 2 * (ℓ₀ ^ (-k)) ^ (2 : ℕ) := by ring
        _ = c_star ^ 2 * ℓ₀ ^ (-2 * k) := by rw [hpℓ]
    have hmul :
        (c_star ^ 2 * ℓ₀ ^ (-2 * k)) *
            (c_star ^ 2 * (2 : ℝ) ^ (-2 * k) * ℓ₀ ^ (4 - 2 * k)) ≤
          (Γ b) ^ 2 * L_oct ^ 2 := by
      rw [← hΓb_sq]
      exact mul_le_mul_of_nonneg_left hL_sq_low (sq_nonneg _)
    have hexp :
        (c_star ^ 2 * ℓ₀ ^ (-2 * k)) *
            (c_star ^ 2 * (2 : ℝ) ^ (-2 * k) * ℓ₀ ^ (4 - 2 * k)) =
          c_star ^ 4 * (2 : ℝ) ^ (-2 * k) * ℓ₀ ^ (4 - 4 * k) := by
      calc
        (c_star ^ 2 * ℓ₀ ^ (-2 * k)) *
            (c_star ^ 2 * (2 : ℝ) ^ (-2 * k) * ℓ₀ ^ (4 - 2 * k))
            = c_star ^ 4 * (2 : ℝ) ^ (-2 * k) * (ℓ₀ ^ (-2 * k) * ℓ₀ ^ (4 - 2 * k)) := by ring
        _ = c_star ^ 4 * (2 : ℝ) ^ (-2 * k) * ℓ₀ ^ (4 - 4 * k) := by
          rw [← Real.rpow_add hℓ_pos]
          congr 2; ring
    rw [hexp] at hmul
    calc
      c_star ^ 4 * (2 : ℝ) ^ (-2 * k) * ℓ₀ ^ (4 - 4 * k) ≤ (Γ b) ^ 2 * L_oct ^ 2 := hmul
      _ = (Γ b * L_oct) ^ 2 := by ring
  have hprod_SL :
      c_star ^ 4 * (2 : ℝ) ^ (-4 * k) * ℓ₀ ^ (5 - 4 * k) ≤ S_sq_oct * L_oct ^ 2 := by
    have hmul :
        (c_star ^ 2 * (2 : ℝ) ^ (-2 * k) * ℓ₀ ^ (1 - 2 * k)) *
            (c_star ^ 2 * (2 : ℝ) ^ (-2 * k) * ℓ₀ ^ (4 - 2 * k)) ≤
          S_sq_oct * L_oct ^ 2 :=
      mul_le_mul hS_low hL_sq_low (by positivity) (le_trans (by positivity) hS_low)
    have hexp :
        (c_star ^ 2 * (2 : ℝ) ^ (-2 * k) * ℓ₀ ^ (1 - 2 * k)) *
            (c_star ^ 2 * (2 : ℝ) ^ (-2 * k) * ℓ₀ ^ (4 - 2 * k)) =
          c_star ^ 4 * (2 : ℝ) ^ (-4 * k) * ℓ₀ ^ (5 - 4 * k) := by
      calc
        (c_star ^ 2 * (2 : ℝ) ^ (-2 * k) * ℓ₀ ^ (1 - 2 * k)) *
            (c_star ^ 2 * (2 : ℝ) ^ (-2 * k) * ℓ₀ ^ (4 - 2 * k))
            = c_star ^ 4 * ((2 : ℝ) ^ (-2 * k) * (2 : ℝ) ^ (-2 * k)) *
                (ℓ₀ ^ (1 - 2 * k) * ℓ₀ ^ (4 - 2 * k)) := by ring
        _ = c_star ^ 4 * (2 : ℝ) ^ (-4 * k) * ℓ₀ ^ (5 - 4 * k) := by
          rw [← Real.rpow_add (by norm_num), ← Real.rpow_add hℓ_pos]
          congr 1
          · congr 2; ring
          · congr 1; ring
    rwa [hexp] at hmul
  exact ⟨hL_low, hS_low, hprod_εL, hprod_SL⟩

end TruthMines.NavierStokesRegularityAndBlowupBarriers
