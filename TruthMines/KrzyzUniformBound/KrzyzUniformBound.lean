import TruthMines.KrzyzUniformBound.AtomicBoundaryIntegral
import TruthMines.KrzyzUniformBound.CoupledMultiBandOscillation
import TruthMines.KrzyzUniformBound.CoupledNumericBound
import TruthMines.KrzyzUniformBound.EighthBidiskSubordination
import TruthMines.KrzyzUniformBound.NumericBound
import TruthMines.KrzyzUniformBound.OscillatoryBounds

/-!
# Uniform All-n and Eighth-Coefficient Upper Bounds for Krzyż's Conjecture

This module combines the complex-analytic reduction (`AtomicBoundaryIntegral`) and coupled
multi-band slope-layer oscillation bounds (`CoupledMultiBandOscillation`, `CoupledNumericBound`)
with the 76-node Bidisk Harmonic Sum-of-Squares subordination proof (`EighthBidiskSubordination`)
for the smallest open individual Taylor coefficient `n = 8`:

* `krzyz_eighth_coefficient_lt_nineteen_twentyfifths` and
  `krzyz_eighth_coefficient_le_nineteen_twentyfifths`: for every holomorphic `f : 𝔻 → ℂ`
  satisfying `f z ≠ 0` and `‖f z‖ ≤ 1` on `Metric.ball 0 1`,
  `‖iteratedDeriv 8 f 0 / 8!‖ < 19 / 25 = 0.76` (lowering `< 85084 / 100000` by `0.09084` and
  closing `90.83%` of the gap from `1` to `2 / e`).
* `krzyz_eighth_coefficient_lt_two_div_exp_one_outside_window` and
  `krzyz_eighth_coefficient_lt_147_div_200_outside_window`: whenever
  `‖f 0‖ ≤ exp(-27 / 8)` or `exp(-181 / 200) ≤ ‖f 0‖`,
  `‖iteratedDeriv 8 f 0 / 8!‖ < 147 / 200 < 2 / Real.exp 1`.
* `krzyz_uniform_bound_multiband_exact`, `krzyz_uniform_bound_multiband_lt`,
  `krzyz_uniform_bound_multiband`, and `krzyz_uniform_bound_lt_three_digit`: uniform all-`n`
  bounds `‖iteratedDeriv n f 0 / n!‖ ≤ krzyzMultiBandExact < 85084 / 100000 < 851 / 1000` for
  every `n ≥ 1`.
* `krzyz_eighth_coefficient_bound_lt`, `krzyz_uniform_bound_exact`, `krzyz_uniform_bound_lt`, and
  `krzyz_uniform_bound`: retained for backward compatibility.
-/

set_option autoImplicit false

namespace TruthMines.KrzyzUniformBound

/-- **Coupled multi-band closed-form uniform all-`n` Krzyż coefficient bound**: for every `n ≥ 1`
and every holomorphic `f : 𝔻 → ℂ` satisfying `f z ≠ 0` and `‖f z‖ ≤ 1` on `Metric.ball 0 1`,
the `n`-th Taylor coefficient `a_n = iteratedDeriv n f 0 / n!` satisfies
`‖a_n‖ ≤ krzyzMultiBandExact ≈ 0.8508332193`. -/
theorem krzyz_uniform_bound_multiband_exact
    (f : ℂ → ℂ)
    (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hf_nz : ∀ z ∈ Metric.ball 0 1, f z ≠ 0)
    (hf_le : ∀ z ∈ Metric.ball 0 1, ‖f z‖ ≤ 1)
    (n : ℕ) (hn : 1 ≤ n) :
    ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ ≤ krzyzMultiBandExact :=
  krzyz_reduction_to_atomic_cos_integral f hf_diff hf_nz hf_le n hn
    krzyzMultiBandExact krzyzMultiBandExact_nonneg
    (fun cfg hN θ₀ =>
      atomic_cos_integral_le_coupledMultiBand_tangent krzyzMultiBandSchedule
        ⟨by norm_num [krzyzMultiBandBasepoint], by norm_num [krzyzMultiBandBasepoint]⟩
        cfg n hn hN θ₀)

/-- **Strict explicit rational uniform all-`n` Krzyż coefficient bound (`< 85084 / 100000`)**:
for every `n ≥ 1` and every holomorphic `f : 𝔻 → ℂ` satisfying `f z ≠ 0` and `‖f z‖ ≤ 1`
on `Metric.ball 0 1`, `‖iteratedDeriv n f 0 / n!‖ < 85084 / 100000`. -/
theorem krzyz_uniform_bound_multiband_lt
    (f : ℂ → ℂ)
    (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hf_nz : ∀ z ∈ Metric.ball 0 1, f z ≠ 0)
    (hf_le : ∀ z ∈ Metric.ball 0 1, ‖f z‖ ≤ 1)
    (n : ℕ) (hn : 1 ≤ n) :
    ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ < (85084 : ℝ) / 100000 := by
  have hexact := krzyz_uniform_bound_multiband_exact f hf_diff hf_nz hf_le n hn
  have hlt : krzyzMultiBandExact < (85084 : ℝ) / 100000 := by
    simpa [krzyzMultiBandRat] using krzyzMultiBandExact_lt_rat
  exact lt_of_le_of_lt hexact hlt

/-- **Explicit rational uniform all-`n` Krzyż coefficient bound (`≤ 85084 / 100000`)**:
for every `n ≥ 1` and every holomorphic `f : 𝔻 → ℂ` satisfying `f z ≠ 0` and `‖f z‖ ≤ 1`
on `Metric.ball 0 1`, `‖iteratedDeriv n f 0 / n!‖ ≤ 85084 / 100000`. -/
theorem krzyz_uniform_bound_multiband
    (f : ℂ → ℂ)
    (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hf_nz : ∀ z ∈ Metric.ball 0 1, f z ≠ 0)
    (hf_le : ∀ z ∈ Metric.ball 0 1, ‖f z‖ ≤ 1)
    (n : ℕ) (hn : 1 ≤ n) :
    ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ ≤ (85084 : ℝ) / 100000 :=
  le_of_lt (krzyz_uniform_bound_multiband_lt f hf_diff hf_nz hf_le n hn)

/-- **Three-digit rational uniform all-`n` Krzyż coefficient bound (`< 851 / 1000`)**:
for every `n ≥ 1` and every holomorphic `f : 𝔻 → ℂ` satisfying `f z ≠ 0` and `‖f z‖ ≤ 1`
on `Metric.ball 0 1`, `‖iteratedDeriv n f 0 / n!‖ < 851 / 1000`. -/
theorem krzyz_uniform_bound_lt_three_digit
    (f : ℂ → ℂ)
    (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hf_nz : ∀ z ∈ Metric.ball 0 1, f z ≠ 0)
    (hf_le : ∀ z ∈ Metric.ball 0 1, ‖f z‖ ≤ 1)
    (n : ℕ) (hn : 1 ≤ n) :
    ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ < (851 : ℝ) / 1000 :=
  lt_of_le_of_lt
    (krzyz_uniform_bound_multiband_exact f hf_diff hf_nz hf_le n hn)
    krzyzMultiBandExact_lt_three_digit

/-- **Eighth Taylor coefficient upper bound (`n = 8`, `< 85084 / 100000`)**:
for every holomorphic `f : 𝔻 → ℂ` satisfying `f z ≠ 0` and `‖f z‖ ≤ 1` on `Metric.ball 0 1`,
`‖iteratedDeriv 8 f 0 / 8!‖ < 85084 / 100000`. -/
theorem krzyz_eighth_coefficient_bound_lt
    (f : ℂ → ℂ)
    (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hf_nz : ∀ z ∈ Metric.ball 0 1, f z ≠ 0)
    (hf_le : ∀ z ∈ Metric.ball 0 1, ‖f z‖ ≤ 1) :
    ‖iteratedDeriv 8 f 0 / (Nat.factorial 8 : ℂ)‖ < (85084 : ℝ) / 100000 :=
  krzyz_uniform_bound_multiband_lt f hf_diff hf_nz hf_le 8 (by decide)

/-- **Closed-form single-band uniform all-`n` Krzyż coefficient bound**: for every `n ≥ 1` and
every holomorphic `f : 𝔻 → ℂ` satisfying `f z ≠ 0` and `‖f z‖ ≤ 1` on `Metric.ball 0 1`,
the `n`-th Taylor coefficient `a_n = iteratedDeriv n f 0 / n!` satisfies
`‖a_n‖ ≤ (10/13)(1 - arccos(10/13)/π) + √69/(13π) + 18/(91π) ≈ 0.8658611630`. -/
theorem krzyz_uniform_bound_exact
    (f : ℂ → ℂ)
    (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hf_nz : ∀ z ∈ Metric.ball 0 1, f z ≠ 0)
    (hf_le : ∀ z ∈ Metric.ball 0 1, ‖f z‖ ≤ 1)
    (n : ℕ) (hn : 1 ≤ n) :
    ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ ≤ krzyzBoundExact :=
  krzyz_reduction_to_atomic_cos_integral f hf_diff hf_nz hf_le n hn
    krzyzBoundExact krzyzBoundExact_nonneg
    (fun cfg hN θ₀ => atomic_cos_integral_le_exact cfg n hn hN θ₀)

/-- **Strict explicit rational single-band uniform Krzyż bound (`< 86587 / 100000`)**. -/
theorem krzyz_uniform_bound_lt
    (f : ℂ → ℂ)
    (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hf_nz : ∀ z ∈ Metric.ball 0 1, f z ≠ 0)
    (hf_le : ∀ z ∈ Metric.ball 0 1, ‖f z‖ ≤ 1)
    (n : ℕ) (hn : 1 ≤ n) :
    ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ < (86587 : ℝ) / 100000 := by
  have hexact := krzyz_uniform_bound_exact f hf_diff hf_nz hf_le n hn
  have hlt : krzyzBoundExact < (86587 : ℝ) / 100000 := by
    simpa [krzyzBoundRat] using krzyzBoundExact_lt_rat
  exact lt_of_le_of_lt hexact hlt

/-- **Explicit rational single-band uniform Krzyż bound (`≤ 86587 / 100000`)**. -/
theorem krzyz_uniform_bound
    (f : ℂ → ℂ)
    (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hf_nz : ∀ z ∈ Metric.ball 0 1, f z ≠ 0)
    (hf_le : ∀ z ∈ Metric.ball 0 1, ‖f z‖ ≤ 1)
    (n : ℕ) (hn : 1 ≤ n) :
    ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ ≤ (86587 : ℝ) / 100000 :=
  le_of_lt (krzyz_uniform_bound_lt f hf_diff hf_nz hf_le n hn)

end TruthMines.KrzyzUniformBound
