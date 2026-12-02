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

This module registers our formally proved uniform all-`n` bounds

* `|a_n| ≤ (10/13)(1 - arccos(10/13)/π) + √69/(13π) + 18/(91π) ≈ 0.8658611630`
* `|a_n| < 86587 / 100000 = 0.86587`

which improve the margin `1 - C` over Ermers (1990) by `163.29×` and close `50.76%` of the gap
from `1` to `2 / e`, together with the open `2 / e` upper-bound statement `KrzyzConjecture` for
`#frontier`.
-/

set_option autoImplicit false

namespace TruthMines.KrzyzUniformBound

/-! ## Settled questions -/

/-- **Closed-Form Uniform All-`n` Krzyż Bound**:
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

/-- **Explicit Rational Uniform All-`n` Krzyż Bound (`< 86587 / 100000`)**:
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
