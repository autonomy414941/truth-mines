import TruthMines.Frontier
import TruthMines.KrzyzUniformBound.KrzyzUniformBound

/-!
# Named Questions and Frontier for the Uniform All-n Krzyż Coefficient Bound

Jan Krzyż (1968) conjectured that if `f(z) = ∑_{n=0}^∞ a_n z^n` is holomorphic on the open unit
disk `𝔻` with `0 < |f(z)| ≤ 1`, then `|a_n| ≤ 2 / e ≈ 0.7357588823` for every `n ≥ 1`, with
equality at rotations of `exp(-(1 + z^n)/(1 - z^n))`.

Individual indices were settled for `n ≤ 5` classically (`n = 1` classical; `n = 2` Krzyż, Reade,
and MacGregor; `n = 3` Hummel, Scheinberg, and Zalcman 1977; `n = 4` Tan 1983 and Brown 1987;
`n = 5` Samaris 2003), and recently for `n = 6` (Wikström, `arXiv:2610.15206`) and `n = 7`
(Xie, `arXiv:2611.00397`; independently verified in Wikström `arXiv:2610.15206v2`).

For uniform upper bounds holding simultaneously for all `n ≥ 1`, Horowitz (*Israel J. Math.* 30,
1978, pp. 285–291) proved `|a_n| ≤ 1 - 1/(3π) + (4/π) sin(1/12) ≈ 0.9998772379`, and R. J. P. M.
Ermers (Ph.D. thesis, Catholic University of Nijmegen, 1990) improved this to
`|a_n| ≤ 4/5 + (4/π) sin(π/20) ≈ 0.9991785470`. S. L. Krushkal published claimed full proofs in
*Journal of Mathematical Sciences* (2022, 2023); Wikström (`arXiv:2610.15206v2`) explicitly notes
that Krushkal's proofs are not generally accepted, and Instanes, Llinares, and Vukotić
(`arXiv:2610.23817`) treat the conjecture as open and cite Horowitz (1978) and Ermers (1990) as
the standing uniform all-`n` bounds.

This module registers our formally proved eighth-coefficient (`n = 8`) and uniform all-`n` bounds:

* `|a_8| < 19 / 25 = 0.76` globally (`KrzyzEighthCoefficientSubSeventySix`, closing `90.83%` of the
  gap from `1` to `2 / e` and lowering `< 85084 / 100000` by `0.09084`),
* `|a_8| < 2 / e` (and `< 147 / 200 = 0.735`) outside the narrow origin-modulus window
  `(exp(-27 / 8), exp(-181 / 200))` (`KrzyzEighthCoefficientOutsideWindowTwoDivE`),
* `|a_n| ≤ krzyzMultiBandExact ≈ 0.8508332193 < 85084 / 100000` uniformly for all `n ≥ 1`,

together with the open `2 / e` upper-bound statements `KrzyzEighthCoefficientConjecture` and
`KrzyzConjecture` for `#frontier`.
-/

set_option autoImplicit false

namespace TruthMines.KrzyzUniformBound

/-! ## Settled questions -/

/-- **Global Eighth-Coefficient Upper Bound for Krzyż's Conjecture (`n = 8`, `< 19 / 25 = 0.76`)**:
For every holomorphic `f : 𝔻 → ℂ` with `f z ≠ 0` and `‖f z‖ ≤ 1` on `Metric.ball 0 1`,
`‖iteratedDeriv 8 f 0 / 8!‖ < 19 / 25`, lowering the uniform all-`n` bound `< 85084 / 100000` by
`0.09084` and closing `90.83%` of the gap from `1` to `2 / e`. -/
@[open_question, search_keys "Krzyz conjecture n=8" "eighth coefficient" "19/25" "0.76" "Bidisk Harmonic SOS"]
def KrzyzEighthCoefficientSubSeventySix : Prop :=
  ∀ (f : ℂ → ℂ),
    DifferentiableOn ℂ f (Metric.ball 0 1) →
    (∀ z ∈ Metric.ball 0 1, f z ≠ 0) →
    (∀ z ∈ Metric.ball 0 1, ‖f z‖ ≤ 1) →
      ‖iteratedDeriv 8 f 0 / (Nat.factorial 8 : ℂ)‖ < (19 : ℝ) / 25

/-- Proof of `KrzyzEighthCoefficientSubSeventySix` from
`krzyz_eighth_coefficient_lt_nineteen_twentyfifths`. -/
theorem krzyzEighthCoefficientSubSeventySix_proved : KrzyzEighthCoefficientSubSeventySix :=
  fun f hf_diff hf_nz hf_le =>
    krzyz_eighth_coefficient_lt_nineteen_twentyfifths f hf_diff hf_nz hf_le

/-- **Strict `< 2 / e` Eighth-Coefficient Bound Outside `(exp(-27 / 8), exp(-181 / 200))`**:
For every holomorphic `f : 𝔻 → ℂ` with `f z ≠ 0` and `‖f z‖ ≤ 1` on `Metric.ball 0 1`,
whenever `‖f 0‖ ≤ exp(-27 / 8)` or `exp(-181 / 200) ≤ ‖f 0‖`,
`‖iteratedDeriv 8 f 0 / 8!‖ < 2 / Real.exp 1`. -/
@[open_question, search_keys "Krzyz conjecture n=8" "eighth coefficient" "2/e" "origin modulus window" "F. Wiener inequality"]
def KrzyzEighthCoefficientOutsideWindowTwoDivE : Prop :=
  ∀ (f : ℂ → ℂ),
    DifferentiableOn ℂ f (Metric.ball 0 1) →
    (∀ z ∈ Metric.ball 0 1, f z ≠ 0) →
    (∀ z ∈ Metric.ball 0 1, ‖f z‖ ≤ 1) →
    (‖f 0‖ ≤ Real.exp (-(27 / 8 : ℝ)) ∨ Real.exp (-(181 / 200 : ℝ)) ≤ ‖f 0‖) →
      ‖iteratedDeriv 8 f 0 / (Nat.factorial 8 : ℂ)‖ < 2 / Real.exp 1

/-- Proof of `KrzyzEighthCoefficientOutsideWindowTwoDivE` from
`krzyz_eighth_coefficient_lt_two_div_exp_one_outside_window`. -/
theorem krzyzEighthCoefficientOutsideWindowTwoDivE_proved :
    KrzyzEighthCoefficientOutsideWindowTwoDivE :=
  fun f hf_diff hf_nz hf_le hwin =>
    krzyz_eighth_coefficient_lt_two_div_exp_one_outside_window f hf_diff hf_nz hf_le hwin

/-- **Coupled Multi-Band Closed-Form Uniform All-`n` Krzyż Bound**:
For every `n ≥ 1` and every holomorphic `f : 𝔻 → ℂ` with `f z ≠ 0` and `‖f z‖ ≤ 1` on
`Metric.ball 0 1`, `‖iteratedDeriv n f 0 / n!‖ ≤ krzyzMultiBandExact ≈ 0.8508332193`,
strictly sharpening `krzyzBoundExact` and improving Ermers (1990, `0.9991785470`) by `181.59×`
in `1 - C`. -/
@[open_question, search_keys "Krzyz conjecture" "coupled multi-band bound" "0.85084" "Ermers 1990" "nonvanishing H infinity"]
def KrzyzUniformBoundMultiBandExact : Prop :=
  ∀ (f : ℂ → ℂ),
    DifferentiableOn ℂ f (Metric.ball 0 1) →
    (∀ z ∈ Metric.ball 0 1, f z ≠ 0) →
    (∀ z ∈ Metric.ball 0 1, ‖f z‖ ≤ 1) →
    ∀ n : ℕ, 1 ≤ n →
      ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ ≤ krzyzMultiBandExact

/-- Proof of `KrzyzUniformBoundMultiBandExact` from `krzyz_uniform_bound_multiband_exact`. -/
theorem krzyzUniformBoundMultiBandExact_proved : KrzyzUniformBoundMultiBandExact :=
  fun f hf_diff hf_nz hf_le n hn => krzyz_uniform_bound_multiband_exact f hf_diff hf_nz hf_le n hn

/-- **Explicit Rational Coupled Multi-Band Uniform All-`n` Krzyż Bound (`< 85084 / 100000`)**:
For every `n ≥ 1` and every holomorphic `f : 𝔻 → ℂ` with `f z ≠ 0` and `‖f z‖ ≤ 1` on
`Metric.ball 0 1`, `‖iteratedDeriv n f 0 / n!‖ < 85084 / 100000`. -/
@[open_question, search_keys "Krzyz conjecture" "0.85084" "85084/100000" "bounded nonvanishing" "Taylor coefficient bound"]
def KrzyzUniformBoundMultiBandRational : Prop :=
  ∀ (f : ℂ → ℂ),
    DifferentiableOn ℂ f (Metric.ball 0 1) →
    (∀ z ∈ Metric.ball 0 1, f z ≠ 0) →
    (∀ z ∈ Metric.ball 0 1, ‖f z‖ ≤ 1) →
    ∀ n : ℕ, 1 ≤ n →
      ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ < (85084 : ℝ) / 100000

/-- Proof of `KrzyzUniformBoundMultiBandRational` from `krzyz_uniform_bound_multiband_lt`. -/
theorem krzyzUniformBoundMultiBandRational_proved : KrzyzUniformBoundMultiBandRational :=
  fun f hf_diff hf_nz hf_le n hn => krzyz_uniform_bound_multiband_lt f hf_diff hf_nz hf_le n hn

/-- **Closed-Form Single-Band Uniform All-`n` Krzyż Bound**:
For every `n ≥ 1` and every holomorphic `f : 𝔻 → ℂ` with `f z ≠ 0` and `‖f z‖ ≤ 1` on
`Metric.ball 0 1`, `‖iteratedDeriv n f 0 / n!‖ ≤ krzyzBoundExact ≈ 0.8658611630`,
improving Ermers (1990, `0.9991785470`) by `163.29×` in `1 - C`. -/
@[open_question, search_keys "Krzyz conjecture" "uniform bound" "Ermers 1990" "Horowitz 1978" "nonvanishing H infinity"]
def KrzyzUniformBoundExact : Prop :=
  ∀ (f : ℂ → ℂ),
    DifferentiableOn ℂ f (Metric.ball 0 1) →
    (∀ z ∈ Metric.ball 0 1, f z ≠ 0) →
    (∀ z ∈ Metric.ball 0 1, ‖f z‖ ≤ 1) →
    ∀ n : ℕ, 1 ≤ n →
      ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ ≤ krzyzBoundExact

/-- Proof of `KrzyzUniformBoundExact` from `krzyz_uniform_bound_exact`. -/
theorem krzyzUniformBoundExact_proved : KrzyzUniformBoundExact :=
  fun f hf_diff hf_nz hf_le n hn => krzyz_uniform_bound_exact f hf_diff hf_nz hf_le n hn

/-- **Explicit Rational Single-Band Uniform All-`n` Krzyż Bound (`< 86587 / 100000`)**:
For every `n ≥ 1` and every holomorphic `f : 𝔻 → ℂ` with `f z ≠ 0` and `‖f z‖ ≤ 1` on
`Metric.ball 0 1`, `‖iteratedDeriv n f 0 / n!‖ < 86587 / 100000`. -/
@[open_question, search_keys "Krzyz conjecture" "0.86587" "bounded nonvanishing" "Taylor coefficient bound"]
def KrzyzUniformBoundRational : Prop :=
  ∀ (f : ℂ → ℂ),
    DifferentiableOn ℂ f (Metric.ball 0 1) →
    (∀ z ∈ Metric.ball 0 1, f z ≠ 0) →
    (∀ z ∈ Metric.ball 0 1, ‖f z‖ ≤ 1) →
    ∀ n : ℕ, 1 ≤ n →
      ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ < (86587 : ℝ) / 100000

/-- Proof of `KrzyzUniformBoundRational` from `krzyz_uniform_bound_lt`. -/
theorem krzyzUniformBoundRational_proved : KrzyzUniformBoundRational :=
  fun f hf_diff hf_nz hf_le n hn => krzyz_uniform_bound_lt f hf_diff hf_nz hf_le n hn

/-! ## Open next questions in the vein -/

/-- **Krzyż's Conjecture for the Eighth Coefficient (`n = 8`)**:
Does every holomorphic `f : 𝔻 → ℂ` with `f z ≠ 0` and `‖f z‖ ≤ 1` on `Metric.ball 0 1` satisfy
`‖iteratedDeriv 8 f 0 / 8!‖ ≤ 2 / e`? (Smallest open fixed coefficient index following `n = 6`
Wikström `arXiv:2610.15206` and `n = 7` Xie `arXiv:2611.00397`; currently bounded above by
`< 19 / 25 = 0.76` globally via `krzyz_eighth_coefficient_lt_nineteen_twentyfifths` and settled
with `< 2 / e` outside `‖f 0‖ ∈ (exp(-27 / 8), exp(-181 / 200))` via
`krzyz_eighth_coefficient_lt_two_div_exp_one_outside_window`.) -/
@[open_question, search_keys "Krzyz conjecture n=8" "eighth coefficient" "2/e" "nonvanishing analytic functions"]
def KrzyzEighthCoefficientConjecture : Prop :=
  ∀ (f : ℂ → ℂ),
    DifferentiableOn ℂ f (Metric.ball 0 1) →
    (∀ z ∈ Metric.ball 0 1, f z ≠ 0) →
    (∀ z ∈ Metric.ball 0 1, ‖f z‖ ≤ 1) →
      ‖iteratedDeriv 8 f 0 / (Nat.factorial 8 : ℂ)‖ ≤ 2 / Real.exp 1

/-- **Krzyż Coefficient Bound Conjecture (1968)**:
Does every holomorphic `f : 𝔻 → ℂ` with `f z ≠ 0` and `‖f z‖ ≤ 1` on `Metric.ball 0 1` satisfy
`‖iteratedDeriv n f 0 / n!‖ ≤ 2 / e` for all `n ≥ 1`? (This states the sharp upper-bound part
of Krzyż's conjecture; the full conjecture also characterizes equality at rotations of
`exp(-(1 + z^n)/(1 - z^n))`.) -/
@[open_question, search_keys "Krzyz conjecture" "2/e" "Jan Krzyz 1968" "nonvanishing analytic functions"]
def KrzyzConjecture : Prop :=
  ∀ (f : ℂ → ℂ),
    DifferentiableOn ℂ f (Metric.ball 0 1) →
    (∀ z ∈ Metric.ball 0 1, f z ≠ 0) →
    (∀ z ∈ Metric.ball 0 1, ‖f z‖ ≤ 1) →
    ∀ n : ℕ, 1 ≤ n →
      ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ ≤ 2 / Real.exp 1

end TruthMines.KrzyzUniformBound
