import Mathlib.Analysis.Calculus.DiffContOnCl
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.HardyZ
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.SumCoeff

/-!
# Alternating Dirichlet Eta Analytic Continuation, Unconditional Critical-Strip Bounds on `riemannZeta` / `hardyZ`, and Cauchy Derivative Estimates

Proves unconditionally in pure-kernel Lean 4 — directly on Mathlib's `riemannZeta`, `deriv riemannZeta`,
`hardyZ`, and `LSeries` — explicit global polynomial bounds on `riemannZeta` and its derivatives
across the critical strip `0 < Re s < 1` and critical line `Re s = 1 / 2`:

1. **Bounded-Partial-Sum Parametric Bochner–Abel Analytic Continuation (`abelZeroContinuation_spec`)**:
   For any `f : ℕ → ℂ` with `‖∑_{1 ≤ k ≤ n} f(k)‖ ≤ C` (`n ≥ 1`), `abelZeroContinuation f` is
   analytic on the entire right half-plane `{0 < s.re}`, agrees with `LSeries f` wherever
   `LSeriesSummable f s`, and satisfies `‖abelZeroContinuation f s‖ ≤ C * ‖s‖ / s.re`.
2. **Global Functional Identity of the Alternating Dirichlet Eta Function
   (`one_sub_two_cpow_mul_riemannZeta_eq_dirichletEta`)**:
   Via Dirichlet convolution `etaFactorSeq ⍟ 1 = altSign` on `{1 < s.re}` and overlapping convex
   preconnected continuation across `{0 < s.re, 0 < s.im}`, `{0 < s.re < 1}`, and
   `{0 < s.re, s.im < 0}`, proves `(1 - 2 ^ (1 - s)) * riemannZeta s = dirichletEta s` for **all**
   `s ∈ ℂ` with `0 < s.re` and `s ≠ 1`, together with `‖dirichletEta s‖ ≤ ‖s‖ / s.re`.
3. **Unconditional Explicit Critical-Strip, `hardyZ`, and Cauchy Derivative Bounds
   (`riemannZeta_critical_strip_explicit_bound`, `riemannZeta_critical_line_explicit_bound`,
   `hardyZ_explicit_linear_bound`, `riemannZeta_quarter_strip_linear_bound`,
   `deriv_riemannZeta_critical_line_explicit_bound`,
   `iterated_deriv_two_riemannZeta_critical_line_bound`)**:
   - On `0 < s.re < 1`: `‖riemannZeta s‖ ≤ ‖s‖ / (s.re * ((2 : ℝ) ^ (1 - s.re) - 1))`.
   - On `Re s = 1 / 2` (`∀ t : ℝ`):
     `|hardyZ t| = ‖riemannZeta (1 / 2 + t * I)‖ ≤ 2 * (√2 + 1) * √(1 / 4 + t ^ 2)`.
   - On `1 / 4 ≤ z.re ≤ 3 / 4`: `‖riemannZeta z‖ ≤ 24 * ‖z‖`.
   - Applying Cauchy's sphere inequality twice (`Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`)
     yields for **every** `t : ℝ`:
     `‖deriv riemannZeta (1 / 2 + t * I)‖ ≤ 96 * (√(1 / 4 + t ^ 2) + 1 / 4)` and
     `‖deriv (deriv riemannZeta) (1 / 2 + t * I)‖ ≤ 1536 * (√(1 / 4 + t ^ 2) + 1 / 4)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.ZetaMomentsLindelofAndDivisorBarriers

open scoped Real Topology
open Complex Finset Filter MeasureTheory Set

/-! ## Section 1: Parametric Bochner–Abel analytic continuation on `{0 < s.re}` -/

/-- Parametric Abel integral continuation `s * ∫_{t > 1} (∑_{1 ≤ k ≤ ⌊t⌋} f(k)) * t ^ (-(s + 1)) dt`. -/
noncomputable def abelZeroContinuation (f : ℕ → ℂ) (s : ℂ) : ℂ :=
  s * ∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, f k) * (t : ℂ) ^ (-(s + 1))

private theorem hasDerivAt_ofReal_cpow_neg_succ {t : ℝ} (ht : 1 < t) (z : ℂ) :
    HasDerivAt (fun w : ℂ => (t : ℂ) ^ (-(w + 1)))
      (-((Real.log t : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1))) z := by
  have ht_pos : 0 < t := lt_trans zero_lt_one ht
  have ht_ne0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
  have hlog : Complex.log (t : ℂ) = ((Real.log t : ℝ) : ℂ) := (Complex.ofReal_log ht_pos.le).symm
  have hlin : HasDerivAt (fun w : ℂ => -(w + 1)) (-1 : ℂ) z := by
    have h1 : HasDerivAt (fun w : ℂ => w + 1) (1 : ℂ) z := (hasDerivAt_id z).add_const 1
    exact h1.neg
  have hcpow := hlin.const_cpow (Or.inl ht_ne0)
  refine hcpow.congr_deriv ?_
  rw [hlog]
  ring

private theorem log_le_inv_mul_rpow {t r : ℝ} (ht : 1 < t) (hr : 0 < r) :
    Real.log t ≤ (1 / r) * t ^ r := by
  have ht_pos : 0 < t := lt_trans zero_lt_one ht
  have htr_pos : 0 < t ^ r := Real.rpow_pos_of_pos ht_pos r
  have h1 : Real.log (t ^ r) ≤ t ^ r - 1 := Real.log_le_sub_one_of_pos htr_pos
  rw [Real.log_rpow ht_pos] at h1
  have h2 : r * Real.log t ≤ t ^ r := by linarith
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hr, mul_comm]
  exact h2

/-- **Parametric Bochner–Abel Continuation Theorem for Bounded Partial Sums (`β = 0`)**:
If `‖∑_{1 ≤ k ≤ n} f(k)‖ ≤ C` for all `n ≥ 1` (`0 ≤ C`), then `abelZeroContinuation f` is analytic
on `{0 < s.re}`, satisfies `‖abelZeroContinuation f s‖ ≤ C * ‖s‖ / s.re`, and equals `LSeries f s`
whenever `0 < s.re` and `LSeriesSummable f s`. -/
theorem abelZeroContinuation_spec {f : ℕ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hsum_bd : ∀ n : ℕ, 1 ≤ n → ‖∑ k ∈ Finset.Icc 1 n, f k‖ ≤ C) :
    AnalyticOnNhd ℂ (abelZeroContinuation f) {s : ℂ | 0 < s.re} ∧
    (∀ s : ℂ, 0 < s.re →
      DifferentiableAt ℂ (abelZeroContinuation f) s ∧
      ‖abelZeroContinuation f s‖ ≤ C * ‖s‖ / s.re) ∧
    (∀ s : ℂ, 0 < s.re → LSeriesSummable f s → abelZeroContinuation f s = LSeries f s) := by
  let S_step : ℝ → ℂ := fun t => ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, f k
  have hS_meas : Measurable S_step := by
    refine Measurable.comp (f := Nat.floor) (g := fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, f k) ?_
      Nat.measurable_floor
    exact measurable_of_countable _
  have hS_bd : ∀ t : ℝ, 1 < t → ‖S_step t‖ ≤ C := by
    intro t ht
    have hfl : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by norm_num; exact ht.le)
    exact hsum_bd ⌊t⌋₊ hfl
  have hopen_U : IsOpen {s : ℂ | 0 < s.re} :=
    continuous_re.isOpen_preimage _ isOpen_Ioi
  have hpoint : ∀ s₀ : ℂ, 0 < s₀.re →
      DifferentiableAt ℂ (abelZeroContinuation f) s₀ ∧
      ‖abelZeroContinuation f s₀‖ ≤ C * ‖s₀‖ / s₀.re := by
    intro s₀ hs₀
    let r : ℝ := s₀.re / 3
    have hr_pos : 0 < r := by dsimp [r]; linarith
    let μ : Measure ℝ := volume.restrict (Set.Ioi (1 : ℝ))
    let F : ℂ → ℝ → ℂ := fun z t => S_step t * (t : ℂ) ^ (-(z + 1))
    let F' : ℂ → ℝ → ℂ := fun z t =>
      S_step t * (-((Real.log t : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1)))
    let bound : ℝ → ℝ := fun t => (C / r) * t ^ (-(r + 1))
    have hball_re : ∀ z ∈ Metric.ball s₀ r, 2 * r < z.re := by
      intro z hz
      rw [Metric.mem_ball, Complex.dist_eq] at hz
      have hre_diff : |z.re - s₀.re| ≤ ‖z - s₀‖ := Complex.abs_re_le_norm (z - s₀)
      have h1 := (abs_lt.mp (lt_of_le_of_lt hre_diff hz)).1
      dsimp [r] at h1 ⊢
      linarith
    have hae_gt1 : ∀ᵐ t ∂μ, 1 < t :=
      ae_restrict_mem measurableSet_Ioi
    have hF_meas : ∀ᶠ z in 𝓝 s₀, AEStronglyMeasurable (F z) μ := by
      refine Filter.Eventually.of_forall fun z => ?_
      have hcpow_cont : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-(z + 1))) (Set.Ioi (1 : ℝ)) := by
        intro t ht
        have ht_pos : 0 < t := lt_trans zero_lt_one ht
        exact (Complex.continuousAt_ofReal_cpow_const t (-(z + 1))
          (Or.inr ht_pos.ne')).continuousWithinAt
      have hmeas_cpow : AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ (-(z + 1))) μ :=
        hcpow_cont.aestronglyMeasurable measurableSet_Ioi
      exact hS_meas.aestronglyMeasurable.mul hmeas_cpow
    have hF_int_s₀ : Integrable (F s₀) μ := by
      have hint_dom : Integrable (fun t : ℝ => C * t ^ (-(s₀.re + 1))) μ :=
        (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul C
      refine hint_dom.mono' hF_meas.self_of_nhds ?_
      filter_upwards [hae_gt1] with t ht
      have ht_pos : 0 < t := lt_trans zero_lt_one ht
      dsimp [F]
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
      have hre_eq : (-(s₀ + 1)).re = -(s₀.re + 1) := by simp
      rw [hre_eq]
      exact mul_le_mul_of_nonneg_right (hS_bd t ht) (Real.rpow_nonneg ht_pos.le _)
    have hF'_meas : AEStronglyMeasurable (F' s₀) μ := by
      have hlog_cont : ContinuousOn (fun t : ℝ => -((Real.log t : ℝ) : ℂ)) (Set.Ioi (1 : ℝ)) :=
        (Complex.continuous_ofReal.comp_continuousOn (Real.continuousOn_log.mono
          (fun t (ht : 1 < t) => (lt_trans zero_lt_one ht).ne'))).neg
      have hcpow_cont : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-(s₀ + 1))) (Set.Ioi (1 : ℝ)) := by
        intro t ht
        have ht_pos : 0 < t := lt_trans zero_lt_one ht
        exact (Complex.continuousAt_ofReal_cpow_const t (-(s₀ + 1))
          (Or.inr ht_pos.ne')).continuousWithinAt
      exact hS_meas.aestronglyMeasurable.mul
        ((hlog_cont.mul hcpow_cont).aestronglyMeasurable measurableSet_Ioi)
    have h_bound_ae : ∀ᵐ t ∂μ, ∀ z ∈ Metric.ball s₀ r, ‖F' z t‖ ≤ bound t := by
      filter_upwards [hae_gt1] with t ht z hz
      have ht_pos : 0 < t := lt_trans zero_lt_one ht
      have hlog_pos : 0 ≤ Real.log t := Real.log_nonneg ht.le
      have hz_re : 2 * r < z.re := hball_re z hz
      dsimp [F', bound]
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hlog_pos, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
      have hre_eq : (-(z + 1)).re = -(z.re + 1) := by simp
      rw [hre_eq]
      have h1 : ‖S_step t‖ ≤ C := hS_bd t ht
      have h2 : Real.log t ≤ (1 / r) * t ^ r := log_le_inv_mul_rpow ht hr_pos
      have h3 : t ^ (-(z.re + 1)) ≤ t ^ (-(2 * r + 1)) :=
        Real.rpow_le_rpow_of_exponent_le ht.le (by linarith)
      calc ‖S_step t‖ * (Real.log t * t ^ (-(z.re + 1)))
          ≤ C * (((1 / r) * t ^ r) * t ^ (-(2 * r + 1))) := by
            refine mul_le_mul h1 (mul_le_mul h2 h3 (by positivity) (by positivity))
              (by positivity) hC
        _ = (C / r) * (t ^ r * t ^ (-(2 * r + 1))) := by ring
        _ = (C / r) * t ^ (-(r + 1)) := by
            rw [← Real.rpow_add ht_pos]
            congr 1
            ring
    have hbound_int : Integrable bound μ :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul (C / r)
    have h_diff : ∀ᵐ t ∂μ, ∀ z ∈ Metric.ball s₀ r, HasDerivAt (fun w => F w t) (F' z t) z := by
      filter_upwards [hae_gt1] with t ht z _
      exact (hasDerivAt_ofReal_cpow_neg_succ ht z).const_mul (S_step t)
    obtain ⟨_, hInt_deriv⟩ :=
      hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (Metric.ball_mem_nhds s₀ hr_pos) hF_meas hF_int_s₀ hF'_meas
        h_bound_ae hbound_int h_diff
    have hdiff_s₀ : DifferentiableAt ℂ (abelZeroContinuation f) s₀ :=
      differentiableAt_id.mul hInt_deriv.differentiableAt
    have hint_norm :
        ‖∫ t in Set.Ioi (1 : ℝ), F s₀ t‖ ≤ C / s₀.re := by
      have hint_dom : Integrable (fun t : ℝ => C * t ^ (-(s₀.re + 1))) μ :=
        (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul C
      have hle_norm :
          ‖∫ t, F s₀ t ∂μ‖ ≤ ∫ t, C * t ^ (-(s₀.re + 1)) ∂μ := by
        refine norm_integral_le_of_norm_le hint_dom ?_
        filter_upwards [hae_gt1] with t ht
        have ht_pos : 0 < t := lt_trans zero_lt_one ht
        dsimp [F]
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
        have hre_eq : (-(s₀ + 1)).re = -(s₀.re + 1) := by simp
        rw [hre_eq]
        exact mul_le_mul_of_nonneg_right (hS_bd t ht) (Real.rpow_nonneg ht_pos.le _)
      have hval : ∫ t, C * t ^ (-(s₀.re + 1)) ∂μ = C / s₀.re := by
        dsimp [μ]
        rw [MeasureTheory.integral_const_mul,
            integral_Ioi_rpow_of_lt (by linarith) zero_lt_one]
        have h1 : (1 : ℝ) ^ (-(s₀.re + 1) + 1) = 1 := Real.one_rpow _
        rw [h1]
        have hne : -(s₀.re + 1) + 1 ≠ 0 := by linarith
        field_simp [hs₀.ne', hne]
        ring
      exact hval ▸ hle_norm
    have hfull_norm : ‖abelZeroContinuation f s₀‖ ≤ C * ‖s₀‖ / s₀.re := by
      unfold abelZeroContinuation
      rw [norm_mul]
      calc ‖s₀‖ * ‖∫ t in Set.Ioi (1 : ℝ), F s₀ t‖
          ≤ ‖s₀‖ * (C / s₀.re) := mul_le_mul_of_nonneg_left hint_norm (norm_nonneg s₀)
        _ = C * ‖s₀‖ / s₀.re := by ring
    exact ⟨hdiff_s₀, hfull_norm⟩
  have hdiff_on : DifferentiableOn ℂ (abelZeroContinuation f) {s : ℂ | 0 < s.re} :=
    fun z hz => (hpoint z hz).1.differentiableWithinAt
  have han : AnalyticOnNhd ℂ (abelZeroContinuation f) {s : ℂ | 0 < s.re} :=
    hdiff_on.analyticOnNhd hopen_U
  refine ⟨han, hpoint, fun s hs hsum => ?_⟩
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, f k) =O[atTop] fun n : ℕ => (n : ℝ) ^ (0 : ℝ) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨C, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [Real.rpow_zero, Real.norm_of_nonneg one_pos.le, mul_one]
    exact hsum_bd n hn
  exact (LSeries_eq_mul_integral f le_rfl hs hsum hO).symm

/-! ## Section 2: Alternating Dirichlet eta function and global right-half-plane identity -/

/-- Alternating arithmetic sequence `altSign n = (-1)^(n - 1)` for `n ≥ 1`, with `altSign 0 = 0`. -/
def altSign (n : ℕ) : ℂ :=
  if n = 0 then 0 else if n % 2 = 1 then 1 else -1

/-- Partial sums of `altSign` oscillate in `{0, 1}`. -/
theorem sum_Icc_altSign_eq (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, altSign k = if n % 2 = 1 then 1 else 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
      have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot_mem : m + 1 ∉ Finset.Icc 1 m := by
        simp only [Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert hnot_mem, ih]
      dsimp [altSign]
      rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
      · have hs1 : (m + 1) % 2 = 1 := by omega
        simp [hm0, hs1]
      · have hs0 : (m + 1) % 2 = 0 := by omega
        simp [hm1, hs0]

/-- Every partial sum of `altSign` has norm at most `1`. -/
theorem norm_sum_Icc_altSign_le_one (n : ℕ) :
    ‖∑ k ∈ Finset.Icc 1 n, altSign k‖ ≤ 1 := by
  rw [sum_Icc_altSign_eq]
  split_ifs <;> simp

/-- Holomorphic alternating Dirichlet eta function `η(s)` on `{0 < s.re}`. -/
noncomputable def dirichletEta (s : ℂ) : ℂ :=
  abelZeroContinuation altSign s

/-- Analyticity, sharp norm bound `‖η(s)‖ ≤ ‖s‖ / s.re`, and `LSeries` agreement for `dirichletEta`. -/
theorem dirichletEta_spec :
    AnalyticOnNhd ℂ dirichletEta {s : ℂ | 0 < s.re} ∧
    (∀ s : ℂ, 0 < s.re → DifferentiableAt ℂ dirichletEta s ∧ ‖dirichletEta s‖ ≤ ‖s‖ / s.re) ∧
    (∀ s : ℂ, 0 < s.re → LSeriesSummable altSign s → dirichletEta s = LSeries altSign s) := by
  obtain ⟨han, hpt, heq⟩ :=
    abelZeroContinuation_spec zero_le_one (fun n _ => norm_sum_Icc_altSign_le_one n)
  refine ⟨han, fun s hs => ?_, heq⟩
  obtain ⟨hd, hbd⟩ := hpt s hs
  rw [one_mul] at hbd
  exact ⟨hd, hbd⟩

/-- Two-term Dirichlet factor `etaFactorSeq` representing `1 - 2 ^ (1 - s)`. -/
def etaFactorSeq (n : ℕ) : ℂ :=
  if n = 1 then 1 else if n = 2 then -2 else 0

private theorem etaFactorSeq_LSeriesSummable (s : ℂ) : LSeriesSummable etaFactorSeq s := by
  unfold LSeriesSummable
  refine summable_of_ne_finset_zero (s := ({0, 1, 2} : Finset ℕ)) fun n hn => ?_
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
  rcases hn with ⟨hn0, hn1, hn2⟩
  simp [LSeries.term, hn0, etaFactorSeq, hn1, hn2]

private theorem LSeries_etaFactorSeq_eq (s : ℂ) :
    LSeries etaFactorSeq s = 1 - (2 : ℂ) ^ (1 - s) := by
  unfold LSeries
  rw [tsum_eq_sum (s := ({0, 1, 2} : Finset ℕ)) fun n hn => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    rcases hn with ⟨hn0, hn1, hn2⟩
    simp [LSeries.term, hn0, etaFactorSeq, hn1, hn2]]
  have hdisj01 : (0 : ℕ) ∉ ({1, 2} : Finset ℕ) := by decide
  have hdisj12 : (1 : ℕ) ∉ ({2} : Finset ℕ) := by decide
  rw [Finset.sum_insert hdisj01, Finset.sum_insert hdisj12, Finset.sum_singleton]
  simp only [LSeries.term_zero, zero_add]
  have ht1 : LSeries.term etaFactorSeq s 1 = 1 := by
    simp [LSeries.term, etaFactorSeq, Complex.one_cpow]
  have ht2 : LSeries.term etaFactorSeq s 2 = -((2 : ℂ) ^ (1 - s)) := by
    have h2ne : (2 : ℂ) ≠ 0 := by norm_num
    rw [Complex.cpow_sub _ _ h2ne, Complex.cpow_one]
    simp [LSeries.term, etaFactorSeq, neg_div]
  rw [ht1, ht2]
  ring

private theorem convolution_etaFactorSeq_one :
    LSeries.convolution etaFactorSeq (1 : ℕ → ℂ) = altSign := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [LSeries.convolution, altSign]
  · rw [LSeries.convolution, ArithmeticFunction.mul_apply]
    have hclean :
        (∑ p ∈ Nat.divisorsAntidiagonal n,
          toArithmeticFunction etaFactorSeq p.1 * toArithmeticFunction (1 : ℕ → ℂ) p.2) =
        ∑ p ∈ Nat.divisorsAntidiagonal n, etaFactorSeq p.1 := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Nat.mem_divisorsAntidiagonal] at hp
      have hp1 : p.1 ≠ 0 := fun h0 => hn0 (by rw [← hp.1, h0, zero_mul])
      have hp2 : p.2 ≠ 0 := fun h0 => hn0 (by rw [← hp.1, h0, mul_zero])
      simp [toArithmeticFunction, hp1, hp2]
    rw [hclean]
    by_cases heven : n % 2 = 0
    · obtain ⟨k, rfl⟩ := Nat.dvd_iff_mod_eq_zero.mpr heven
      have hmem1 : ((1, 2 * k) : ℕ × ℕ) ∈ Nat.divisorsAntidiagonal (2 * k) := by
        rw [Nat.mem_divisorsAntidiagonal]; exact ⟨one_mul _, hn0⟩
      have hmem2 : ((2, k) : ℕ × ℕ) ∈ Nat.divisorsAntidiagonal (2 * k) := by
        rw [Nat.mem_divisorsAntidiagonal]; exact ⟨rfl, hn0⟩
      have hsub : ({(1, 2 * k), (2, k)} : Finset (ℕ × ℕ)) ⊆ Nat.divisorsAntidiagonal (2 * k) := by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · exact hmem1
        · exact hmem2
      rw [← Finset.sum_subset hsub]
      · have hne12 : ((1, 2 * k) : ℕ × ℕ) ≠ (2, k) := by simp
        rw [Finset.sum_pair hne12]
        have hmod : (2 * k) % 2 = 0 := Nat.mul_mod_right 2 k
        simp [etaFactorSeq, altSign, hn0, hmod]
        ring
      · intro p hp hnot
        rw [Nat.mem_divisorsAntidiagonal] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        have hp1_ne1 : p.1 ≠ 1 := by
          intro h1
          apply hnot.1
          ext
          · exact h1
          · have hmul := hp.1; rw [h1, one_mul] at hmul; exact hmul
        have hp1_ne2 : p.1 ≠ 2 := by
          intro h2
          apply hnot.2
          ext
          · exact h2
          · have hmul := hp.1; rw [h2] at hmul; exact Nat.mul_left_cancel two_pos hmul
        simp [etaFactorSeq, hp1_ne1, hp1_ne2]
    · have hodd : n % 2 = 1 := by omega
      have hmem1 : ((1, n) : ℕ × ℕ) ∈ Nat.divisorsAntidiagonal n := by
        rw [Nat.mem_divisorsAntidiagonal]; exact ⟨one_mul n, hn0⟩
      have hsub : ({(1, n)} : Finset (ℕ × ℕ)) ⊆ Nat.divisorsAntidiagonal n :=
        Finset.singleton_subset_iff.mpr hmem1
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_singleton]
        simp [etaFactorSeq, altSign, hn0, hodd]
      · intro p hp hnot
        rw [Nat.mem_divisorsAntidiagonal] at hp
        rw [Finset.mem_singleton] at hnot
        have hp1_ne1 : p.1 ≠ 1 := by
          intro h1
          apply hnot
          ext
          · exact h1
          · have hmul := hp.1; rw [h1, one_mul] at hmul; exact hmul
        have hp1_ne2 : p.1 ≠ 2 := by
          intro h2
          have : n % 2 = 0 := by rw [← hp.1, h2]; exact Nat.mul_mod_right 2 p.2
          omega
        simp [etaFactorSeq, hp1_ne1, hp1_ne2]

private theorem convex_comb_gt {c u v a b : ℝ}
    (hu : c < u) (hv : c < v) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    c < a * u + b * v := by
  have hc : c = a * c + b * c := by rw [← add_mul, hab, one_mul]
  rw [hc]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    rw [hb1]; linarith
  · have h1 : a * c < a * u := mul_lt_mul_of_pos_left hu ha_pos
    have h2 : b * c ≤ b * v := mul_le_mul_of_nonneg_left hv.le hb
    linarith

private theorem convex_comb_lt {c u v a b : ℝ}
    (hu : u < c) (hv : v < c) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * u + b * v < c := by
  have hc : c = a * c + b * c := by rw [← add_mul, hab, one_mul]
  rw [hc]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    rw [hb1]; linarith
  · have h1 : a * u < a * c := mul_lt_mul_of_pos_left hu ha_pos
    have h2 : b * v ≤ b * c := mul_le_mul_of_nonneg_left hv.le hb
    linarith

private theorem isPreconnected_convex_set {U : Set ℂ} (hconv : Convex ℝ U) :
    IsPreconnected U := hconv.isPreconnected

private theorem analyticOnNhd_eta_lhs {U : Set ℂ} (hopen : IsOpen U) (hne1 : ∀ z ∈ U, z ≠ 1) :
    AnalyticOnNhd ℂ (fun z : ℂ => (1 - (2 : ℂ) ^ (1 - z)) * riemannZeta z) U := by
  have hdiff_factor : Differentiable ℂ (fun z : ℂ => 1 - (2 : ℂ) ^ (1 - z)) := by
    have h2ne : (2 : ℂ) ≠ 0 := by norm_num
    exact (differentiable_const (1 : ℂ)).sub
      (((differentiable_const (1 : ℂ)).sub differentiable_id).const_cpow (Or.inl h2ne))
  have hdiff_on : DifferentiableOn ℂ (fun z : ℂ => (1 - (2 : ℂ) ^ (1 - z)) * riemannZeta z) U :=
    fun z hz => ((hdiff_factor z).mul (differentiableAt_riemannZeta (hne1 z hz))).differentiableWithinAt
  exact hdiff_on.analyticOnNhd hopen

/-- **Global Right-Half-Plane Functional Identity for `dirichletEta` and `riemannZeta`**:
For every `s ∈ ℂ` with `0 < s.re` and `s ≠ 1`,
`(1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s = dirichletEta s`. -/
theorem one_sub_two_cpow_mul_riemannZeta_eq_dirichletEta {s : ℂ}
    (hs : 0 < s.re) (hs_ne1 : s ≠ 1) :
    (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s = dirichletEta s := by
  obtain ⟨han_eta, _, heq_eta⟩ := dirichletEta_spec
  have h_gt1 : ∀ z : ℂ, 1 < z.re → (1 - (2 : ℂ) ^ (1 - z)) * riemannZeta z = dirichletEta z := by
    intro z hz
    have hsum1 : LSeriesSummable (1 : ℕ → ℂ) z := LSeriesSummable_one_iff.mpr hz
    have hsum_alt : LSeriesSummable altSign z := by
      rw [← convolution_etaFactorSeq_one]
      exact (etaFactorSeq_LSeriesSummable z).convolution hsum1
    rw [heq_eta z (lt_trans zero_lt_one hz) hsum_alt,
        ← convolution_etaFactorSeq_one,
        LSeries_convolution' (etaFactorSeq_LSeriesSummable z) hsum1,
        LSeries_etaFactorSeq_eq z,
        LSeries_one_eq_riemannZeta hz]
  let U_pos : Set ℂ := {z : ℂ | 0 < z.re ∧ 0 < z.im}
  have hopen_pos : IsOpen U_pos :=
    (continuous_re.isOpen_preimage _ isOpen_Ioi).inter
      (continuous_im.isOpen_preimage _ isOpen_Ioi)
  have hconv_pos : Convex ℝ U_pos := by
    intro x hx y hy a b ha hb hab
    rcases hx with ⟨hx1, hx2⟩
    rcases hy with ⟨hy1, hy2⟩
    constructor
    · change 0 < (a • x + b • y).re
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact convex_comb_gt hx1 hy1 ha hb hab
    · change 0 < (a • x + b • y).im
      simp only [Complex.add_im, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      exact convex_comb_gt hx2 hy2 ha hb hab
  have heq_pos : Set.EqOn (fun z : ℂ => (1 - (2 : ℂ) ^ (1 - z)) * riemannZeta z)
      dirichletEta U_pos := by
    have han_l := analyticOnNhd_eta_lhs hopen_pos fun z hz => by
      intro h1; have := hz.2; rw [h1, Complex.one_im] at this; exact lt_irrefl 0 this
    have han_r : AnalyticOnNhd ℂ dirichletEta U_pos := han_eta.mono fun z hz => hz.1
    have hbase : (2 + Complex.I : ℂ) ∈ U_pos := by
      change 0 < (2 + Complex.I : ℂ).re ∧ 0 < (2 + Complex.I : ℂ).im
      norm_num
    have hev : (fun z : ℂ => (1 - (2 : ℂ) ^ (1 - z)) * riemannZeta z) =ᶠ[𝓝 (2 + Complex.I)]
        dirichletEta := by
      have hnhds : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 + Complex.I) :=
        (continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds
          (by norm_num : (1 : ℝ) < (2 + Complex.I).re)
      filter_upwards [hnhds] with z hz
      exact h_gt1 z hz
    exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      han_l han_r (isPreconnected_convex_set hconv_pos) hbase hev
  let U_neg : Set ℂ := {z : ℂ | 0 < z.re ∧ z.im < 0}
  have hopen_neg : IsOpen U_neg :=
    (continuous_re.isOpen_preimage _ isOpen_Ioi).inter
      (continuous_im.isOpen_preimage _ isOpen_Iio)
  have hconv_neg : Convex ℝ U_neg := by
    intro x hx y hy a b ha hb hab
    rcases hx with ⟨hx1, hx2⟩
    rcases hy with ⟨hy1, hy2⟩
    constructor
    · change 0 < (a • x + b • y).re
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact convex_comb_gt hx1 hy1 ha hb hab
    · change (a • x + b • y).im < 0
      simp only [Complex.add_im, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      exact convex_comb_lt hx2 hy2 ha hb hab
  have heq_neg : Set.EqOn (fun z : ℂ => (1 - (2 : ℂ) ^ (1 - z)) * riemannZeta z)
      dirichletEta U_neg := by
    have han_l := analyticOnNhd_eta_lhs hopen_neg fun z hz => by
      intro h1; have := hz.2; rw [h1, Complex.one_im] at this; exact lt_irrefl 0 this
    have han_r : AnalyticOnNhd ℂ dirichletEta U_neg := han_eta.mono fun z hz => hz.1
    have hbase : (2 - Complex.I : ℂ) ∈ U_neg := by
      change 0 < (2 - Complex.I : ℂ).re ∧ (2 - Complex.I : ℂ).im < 0
      norm_num
    have hev : (fun z : ℂ => (1 - (2 : ℂ) ^ (1 - z)) * riemannZeta z) =ᶠ[𝓝 (2 - Complex.I)]
        dirichletEta := by
      have hnhds : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 - Complex.I) :=
        (continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds
          (by norm_num : (1 : ℝ) < (2 - Complex.I).re)
      filter_upwards [hnhds] with z hz
      exact h_gt1 z hz
    exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      han_l han_r (isPreconnected_convex_set hconv_neg) hbase hev
  by_cases hgt : 1 < s.re
  · exact h_gt1 s hgt
  · by_cases him_pos : 0 < s.im
    · exact heq_pos ⟨hs, him_pos⟩
    · by_cases him_neg : s.im < 0
      · exact heq_neg ⟨hs, him_neg⟩
      · have him0 : s.im = 0 := le_antisymm (not_lt.mp him_pos) (not_lt.mp him_neg)
        have hs_lt1 : s.re < 1 := by
          rcases lt_or_eq_of_le (not_lt.mp hgt) with hlt | heq1
          · exact hlt
          · exfalso
            apply hs_ne1
            apply Complex.ext
            · simpa using heq1
            · simpa using him0
        let U_strip : Set ℂ := {z : ℂ | 0 < z.re ∧ z.re < 1}
        have hopen_strip : IsOpen U_strip :=
          (continuous_re.isOpen_preimage _ isOpen_Ioi).inter
            (continuous_re.isOpen_preimage _ isOpen_Iio)
        have hconv_strip : Convex ℝ U_strip := by
          intro x hx y hy a b ha hb hab
          rcases hx with ⟨hx1, hx2⟩
          rcases hy with ⟨hy1, hy2⟩
          constructor
          · change 0 < (a • x + b • y).re
            simp only [Complex.add_re, Complex.real_smul, Complex.mul_re,
              Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
            exact convex_comb_gt hx1 hy1 ha hb hab
          · change (a • x + b • y).re < 1
            simp only [Complex.add_re, Complex.real_smul, Complex.mul_re,
              Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
            exact convex_comb_lt hx2 hy2 ha hb hab
        have han_l := analyticOnNhd_eta_lhs hopen_strip fun z hz => by
          intro h1; have := hz.2; rw [h1, Complex.one_re] at this; exact lt_irrefl 1 this
        have han_r : AnalyticOnNhd ℂ dirichletEta U_strip := han_eta.mono fun z hz => hz.1
        have hbase : ((1 / 2 : ℂ) + Complex.I) ∈ U_strip := by
          change 0 < ((1 / 2 : ℂ) + Complex.I).re ∧ ((1 / 2 : ℂ) + Complex.I).re < 1
          norm_num
        have hev : (fun z : ℂ => (1 - (2 : ℂ) ^ (1 - z)) * riemannZeta z) =ᶠ[𝓝 ((1 / 2 : ℂ) + Complex.I)]
            dirichletEta := by
          have hmem_pos : ((1 / 2 : ℂ) + Complex.I) ∈ U_pos := by
            change 0 < ((1 / 2 : ℂ) + Complex.I).re ∧ 0 < ((1 / 2 : ℂ) + Complex.I).im
            norm_num
          filter_upwards [hopen_pos.mem_nhds hmem_pos] with z hz
          exact heq_pos hz
        exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
          han_l han_r (isPreconnected_convex_set hconv_strip) hbase hev ⟨hs, hs_lt1⟩

/-! ## Section 3: Explicit critical-strip, critical-line (`hardyZ`), and Cauchy derivative bounds -/

/-- **Unconditional Explicit Critical-Strip Upper Bound on `riemannZeta`**:
For every `s ∈ ℂ` in the critical strip `0 < s.re < 1`,
`‖riemannZeta s‖ ≤ ‖s‖ / (s.re * ((2 : ℝ) ^ (1 - s.re) - 1))`. -/
theorem riemannZeta_critical_strip_explicit_bound {s : ℂ}
    (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    ‖riemannZeta s‖ ≤ ‖s‖ / (s.re * ((2 : ℝ) ^ (1 - s.re) - 1)) := by
  have hs_ne1 : s ≠ 1 := by
    intro h1; rw [h1, Complex.one_re] at hs1; exact lt_irrefl 1 hs1
  have hid := one_sub_two_cpow_mul_riemannZeta_eq_dirichletEta hs0 hs_ne1
  have heta_bd : ‖dirichletEta s‖ ≤ ‖s‖ / s.re := (dirichletEta_spec.2.1 s hs0).2
  have hnorm_two : ‖(2 : ℂ) ^ (1 - s)‖ = (2 : ℝ) ^ (1 - s.re) := by
    have h2 : ((2 : ℝ) : ℂ) = (2 : ℂ) := by norm_num
    rw [← h2, Complex.norm_cpow_eq_rpow_re_of_pos two_pos (1 - s)]
    simp
  have hgt1 : 1 < (2 : ℝ) ^ (1 - s.re) :=
    Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) (by linarith)
  have hfac_lb : (2 : ℝ) ^ (1 - s.re) - 1 ≤ ‖1 - (2 : ℂ) ^ (1 - s)‖ := by
    have h1 : ‖(2 : ℂ) ^ (1 - s)‖ - ‖(1 : ℂ)‖ ≤ ‖(2 : ℂ) ^ (1 - s) - 1‖ :=
      norm_sub_norm_le _ _
    rw [norm_sub_rev] at h1
    rw [hnorm_two, norm_one] at h1
    exact h1
  have hfac_pos : 0 < (2 : ℝ) ^ (1 - s.re) - 1 := by linarith
  have hprod_le :
      ((2 : ℝ) ^ (1 - s.re) - 1) * ‖riemannZeta s‖ ≤ ‖s‖ / s.re := by
    calc ((2 : ℝ) ^ (1 - s.re) - 1) * ‖riemannZeta s‖
        ≤ ‖1 - (2 : ℂ) ^ (1 - s)‖ * ‖riemannZeta s‖ :=
          mul_le_mul_of_nonneg_right hfac_lb (norm_nonneg _)
      _ = ‖(1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s‖ := (norm_mul _ _).symm
      _ = ‖dirichletEta s‖ := by rw [hid]
      _ ≤ ‖s‖ / s.re := heta_bd
  have hden_pos : 0 < s.re * ((2 : ℝ) ^ (1 - s.re) - 1) := mul_pos hs0 hfac_pos
  rw [le_div_iff₀ hden_pos]
  have hmul := (le_div_iff₀ hs0).mp hprod_le
  linarith

/-- Norm of `1 / 2 + t * I` is `√(1 / 4 + t ^ 2)`. -/
theorem norm_critical_line_pt (t : ℝ) :
    ‖(1 / 2 : ℂ) + (t : ℂ) * Complex.I‖ = Real.sqrt (1 / 4 + t ^ 2) := by
  have hre : ((1 / 2 : ℂ) + (t : ℂ) * Complex.I).re = 1 / 2 := by simp
  have him : ((1 / 2 : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
  rw [Complex.norm_eq_sqrt_sq_add_sq, hre, him]
  congr 1
  ring

/-- **Unconditional Explicit Critical-Line Upper Bound on `riemannZeta` and `hardyZ`**:
For **every** `t : ℝ`,
`|hardyZ t| = ‖riemannZeta (1 / 2 + t * I)‖ ≤ 2 * (√2 + 1) * √(1 / 4 + t ^ 2)`. -/
theorem riemannZeta_critical_line_explicit_bound (t : ℝ) :
    ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      2 * (Real.sqrt 2 + 1) * Real.sqrt (1 / 4 + t ^ 2) := by
  let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
  have hs_re : s.re = 1 / 2 := by dsimp [s]; simp
  have hbd := riemannZeta_critical_strip_explicit_bound
    (s := s) (by rw [hs_re]; norm_num) (by rw [hs_re]; norm_num)
  rw [hs_re, norm_critical_line_pt t] at hbd
  have hrpow : (2 : ℝ) ^ ((1 : ℝ) - 1 / 2) = Real.sqrt 2 := by
    have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [h1, Real.sqrt_eq_rpow]
  rw [hrpow] at hbd
  have hsqrt2_gt1 : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hsub_ne : Real.sqrt 2 - 1 ≠ 0 := by linarith
  have hrat :
      Real.sqrt (1 / 4 + t ^ 2) / ((1 / 2 : ℝ) * (Real.sqrt 2 - 1)) =
        2 * (Real.sqrt 2 + 1) * Real.sqrt (1 / 4 + t ^ 2) := by
    field_simp [hsub_ne]
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [hsq2]
  rwa [hrat] at hbd

/-- Explicit global linear bound on Mathlib's `hardyZ`. -/
theorem hardyZ_explicit_linear_bound (t : ℝ) :
    |hardyZ t| ≤ 2 * (Real.sqrt 2 + 1) * Real.sqrt (1 / 4 + t ^ 2) := by
  rw [abs_hardyZ]
  exact riemannZeta_critical_line_explicit_bound t

/-- **Unconditional Linear Bound on `riemannZeta` Across the Quarter-Strip `1 / 4 ≤ Re z ≤ 3 / 4`**:
For every `z ∈ ℂ` with `1 / 4 ≤ z.re` and `z.re ≤ 3 / 4`, `‖riemannZeta z‖ ≤ 24 * ‖z‖`. -/
theorem riemannZeta_quarter_strip_linear_bound {z : ℂ}
    (hz_lo : 1 / 4 ≤ z.re) (hz_hi : z.re ≤ 3 / 4) :
    ‖riemannZeta z‖ ≤ 24 * ‖z‖ := by
  have hbd := riemannZeta_critical_strip_explicit_bound
    (lt_of_lt_of_le (by norm_num) hz_lo) (lt_of_le_of_lt hz_hi (by norm_num))
  have htwo_quarter : (7 / 6 : ℝ) ≤ (2 : ℝ) ^ (1 / 4 : ℝ) := by
    have h4 : ((7 / 6 : ℝ) ^ (4 : ℕ)) ≤ ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) := by
      have hrhs : ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
        norm_num
      rw [hrhs]
      norm_num
    by_contra hlt
    have hgt : (2 : ℝ) ^ (1 / 4 : ℝ) < 7 / 6 := not_le.mp hlt
    have hpow_lt := pow_lt_pow_left₀ hgt (by positivity) (by decide : 4 ≠ 0)
    linarith
  have hexp_ge : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 - z.re) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hden_ge : (1 / 24 : ℝ) ≤ z.re * ((2 : ℝ) ^ (1 - z.re) - 1) := by
    have h1 : (1 / 6 : ℝ) ≤ (2 : ℝ) ^ (1 - z.re) - 1 := by linarith
    nlinarith
  calc ‖riemannZeta z‖
      ≤ ‖z‖ / (z.re * ((2 : ℝ) ^ (1 - z.re) - 1)) := hbd
    _ ≤ ‖z‖ / (1 / 24 : ℝ) :=
        div_le_div_of_nonneg_left (norm_nonneg z) (by norm_num) hden_ge
    _ = 24 * ‖z‖ := by ring

/-- **Unconditional Explicit Cauchy Bound on `deriv riemannZeta` Along the Critical Line**:
For **every** `t : ℝ`,
`‖deriv riemannZeta (1 / 2 + t * I)‖ ≤ 96 * (√(1 / 4 + t ^ 2) + 1 / 4)`. -/
theorem deriv_riemannZeta_critical_line_explicit_bound (t : ℝ) :
    ‖deriv riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      96 * (Real.sqrt (1 / 4 + t ^ 2) + 1 / 4) := by
  let c : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
  let U : Set ℂ := {z : ℂ | z ≠ 1}
  have hdiff_U : DifferentiableOn ℂ riemannZeta U :=
    fun z hz => (differentiableAt_riemannZeta hz).differentiableWithinAt
  have hcb_strip : ∀ z ∈ Metric.closedBall c (1 / 4 : ℝ),
      1 / 4 ≤ z.re ∧ z.re ≤ 3 / 4 ∧ ‖z‖ ≤ ‖c‖ + 1 / 4 := by
    intro z hz
    rw [Metric.mem_closedBall, Complex.dist_eq] at hz
    have hre_c : c.re = 1 / 2 := by dsimp [c]; simp
    have hre_diff : |z.re - 1 / 2| ≤ 1 / 4 := by
      rw [← hre_c]; exact le_trans (Complex.abs_re_le_norm (z - c)) hz
    obtain ⟨h1, h2⟩ := abs_le.mp hre_diff
    have hnorm_z : ‖z‖ ≤ ‖c‖ + 1 / 4 := by
      have h1 : ‖z‖ ≤ ‖z - c‖ + ‖c‖ := by
        calc ‖z‖ = ‖(z - c) + c‖ := by congr 1; ring
          _ ≤ ‖z - c‖ + ‖c‖ := norm_add_le _ _
      linarith
    exact ⟨by linarith, by linarith, hnorm_z⟩
  have hcb_U : Metric.closedBall c (1 / 4 : ℝ) ⊆ U := by
    intro z hz h1
    have hhi := (hcb_strip z hz).2.1
    rw [h1, Complex.one_re] at hhi
    norm_num at hhi
  have hd : DiffContOnCl ℂ riemannZeta (Metric.ball c (1 / 4 : ℝ)) :=
    hdiff_U.diffContOnCl_ball hcb_U
  have hsphere : ∀ z ∈ Metric.sphere c (1 / 4 : ℝ),
      ‖riemannZeta z‖ ≤ 24 * (‖c‖ + 1 / 4) := by
    intro z hz
    obtain ⟨hlo, hhi, hnz⟩ := hcb_strip z (Metric.sphere_subset_closedBall hz)
    calc ‖riemannZeta z‖ ≤ 24 * ‖z‖ := riemannZeta_quarter_strip_linear_bound hlo hhi
      _ ≤ 24 * (‖c‖ + 1 / 4) := mul_le_mul_of_nonneg_left hnz (by norm_num)
  have hcauchy :=
    Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0 : ℝ) < 1 / 4) hd hsphere
  dsimp [c] at hcauchy
  rw [norm_critical_line_pt t] at hcauchy
  linarith

/-- **Unconditional Explicit Cauchy Bound on `deriv (deriv riemannZeta)` Along the Critical Line**:
For **every** `t : ℝ`,
`‖deriv (deriv riemannZeta) (1 / 2 + t * I)‖ ≤ 1536 * (√(1 / 4 + t ^ 2) + 1 / 4)`. -/
theorem iterated_deriv_two_riemannZeta_critical_line_bound (t : ℝ) :
    ‖deriv (deriv riemannZeta) ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      1536 * (Real.sqrt (1 / 4 + t ^ 2) + 1 / 4) := by
  let c : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
  let U : Set ℂ := {z : ℂ | z ≠ 1}
  have hdiff_dζ : DifferentiableOn ℂ (deriv riemannZeta) U :=
    fun z hz => (analyticOn_riemannZeta z hz).deriv.differentiableAt.differentiableWithinAt
  have hdiff_ζ : DifferentiableOn ℂ riemannZeta U :=
    fun z hz => (differentiableAt_riemannZeta hz).differentiableWithinAt
  have hcb_quarter : ∀ z ∈ Metric.closedBall c (1 / 4 : ℝ),
      1 / 4 ≤ z.re ∧ z.re ≤ 3 / 4 ∧ ‖z‖ ≤ ‖c‖ + 1 / 4 := by
    intro z hz
    rw [Metric.mem_closedBall, Complex.dist_eq] at hz
    have hre_c : c.re = 1 / 2 := by dsimp [c]; simp
    have hre_diff : |z.re - 1 / 2| ≤ 1 / 4 := by
      rw [← hre_c]; exact le_trans (Complex.abs_re_le_norm (z - c)) hz
    obtain ⟨h1, h2⟩ := abs_le.mp hre_diff
    have hnorm_z : ‖z‖ ≤ ‖c‖ + 1 / 4 := by
      have h1 : ‖z‖ ≤ ‖z - c‖ + ‖c‖ := by
        calc ‖z‖ = ‖(z - c) + c‖ := by congr 1; ring
          _ ≤ ‖z - c‖ + ‖c‖ := norm_add_le _ _
      linarith
    exact ⟨by linarith, by linarith, hnorm_z⟩
  have hcb_eighth_U : Metric.closedBall c (1 / 8 : ℝ) ⊆ U := by
    intro z hz h1
    have hz4 : z ∈ Metric.closedBall c (1 / 4 : ℝ) :=
      Metric.closedBall_subset_closedBall (by norm_num) hz
    have hhi := (hcb_quarter z hz4).2.1
    rw [h1, Complex.one_re] at hhi
    norm_num at hhi
  have hd_dζ : DiffContOnCl ℂ (deriv riemannZeta) (Metric.ball c (1 / 8 : ℝ)) :=
    hdiff_dζ.diffContOnCl_ball hcb_eighth_U
  have hsphere_dζ : ∀ w ∈ Metric.sphere c (1 / 8 : ℝ),
      ‖deriv riemannZeta w‖ ≤ 192 * (‖c‖ + 1 / 4) := by
    intro w hw
    rw [Metric.mem_sphere, Complex.dist_eq] at hw
    have hw_sub : Metric.closedBall w (1 / 8 : ℝ) ⊆ Metric.closedBall c (1 / 4 : ℝ) := by
      intro z hz
      rw [Metric.mem_closedBall, Complex.dist_eq] at hz ⊢
      calc ‖z - c‖ = ‖(z - w) + (w - c)‖ := by congr 1; ring
        _ ≤ ‖z - w‖ + ‖w - c‖ := norm_add_le _ _
        _ ≤ 1 / 8 + 1 / 8 := by rw [hw]; linarith
        _ = 1 / 4 := by norm_num
    have hw_U : Metric.closedBall w (1 / 8 : ℝ) ⊆ U := fun z hz => by
      intro h1
      have hhi := (hcb_quarter z (hw_sub hz)).2.1
      rw [h1, Complex.one_re] at hhi
      norm_num at hhi
    have hd_w : DiffContOnCl ℂ riemannZeta (Metric.ball w (1 / 8 : ℝ)) :=
      hdiff_ζ.diffContOnCl_ball hw_U
    have hsphere_w : ∀ z ∈ Metric.sphere w (1 / 8 : ℝ),
        ‖riemannZeta z‖ ≤ 24 * (‖c‖ + 1 / 4) := by
      intro z hz
      obtain ⟨hlo, hhi, hnz⟩ := hcb_quarter z (hw_sub (Metric.sphere_subset_closedBall hz))
      calc ‖riemannZeta z‖ ≤ 24 * ‖z‖ := riemannZeta_quarter_strip_linear_bound hlo hhi
        _ ≤ 24 * (‖c‖ + 1 / 4) := mul_le_mul_of_nonneg_left hnz (by norm_num)
    have hc1 :=
      Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
        (by norm_num : (0 : ℝ) < 1 / 8) hd_w hsphere_w
    linarith
  have hc2 :=
    Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      (by norm_num : (0 : ℝ) < 1 / 8) hd_dζ hsphere_dζ
  dsimp [c] at hc2
  rw [norm_critical_line_pt t] at hc2
  linarith

end TruthMines.ZetaMomentsLindelofAndDivisorBarriers
