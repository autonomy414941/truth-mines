import TruthMines.Frontier
import TruthMines.ErdosPrimePowerCofactorValues.UpperBound
import TruthMines.ErdosPrimePowerCofactorValues.ExplicitLowerBound

/-!
# Named Questions and Frontier for Erdős's Prime-Power Cofactor Sum $w_1(n)$

In *Congress. Numer.* XXVII (1980), 3–21 (also Guy, *Unsolved Problems in Number Theory*, Problem
B41; OEIS `A028236`, `A066504`), Erdős asked whether the value-counting function
$V(x) = |\{w_1(n) : 1 \le n \le x\}|$ satisfies $V(x) = o(x)$. John M. Campbell
(`arXiv:2611.07617v1`, Nov 5, 2026) solved Erdős's problem negatively by proving qualitatively
that $\liminf_{x \to \infty} V(x) / x > 0$, encouraged explicit bounds on
$\liminf_{x \to \infty} V(x) / x$ in Section 4 (*Conclusion*), and posed the follow-up open
question asking whether the natural density $\lim_{x \to \infty} V(x) / x$ exists.

This module registers the settled explicit two-sided asymptotic density bounds of
`TruthMines.ErdosPrimePowerCofactorValues` alongside Campbell's Section 4 natural-density
existence question.

## Settled Questions

* `ErdosPrimePowerCofactorExplicitDensitySandwich`:
  Unconditional explicit lower and nontrivial upper asymptotic density bounds
  `10^{-12} ≤ liminf_{x → ∞} V(x) / x` and `limsup_{x → ∞} V(x) / x ≤ 17 / 30 < 1`
  for `V(x) = |{w_1(n) : 1 ≤ n ≤ x}|`.

## Open Questions

* `ErdosPrimePowerCofactorNaturalDensityExists`:
  Campbell's follow-up open question (`arXiv:2611.07617v1`, §4 *Conclusion*) asking whether the
  natural density limit `lim_{x → ∞} V(x) / x` exists.
-/

set_option autoImplicit false

namespace TruthMines.ErdosPrimePowerCofactorValues

open Filter Topology

/-! ## Settled questions -/

/-- **Unconditional Explicit Positive Lower Density and Nontrivial Upper Density for $w_1(n)$**:
The value-counting function $V(x) = |\{w_1(n) : 1 \le n \le x\}|$ satisfies both
$\liminf_{x \to \infty} V(x) / x \ge 10^{-12}$ and $\limsup_{x \to \infty} V(x) / x \le 17 / 30$. -/
@[open_question, search_keys "Erdos B41" "prime power cofactor sum" "A028236" "A066504" "Campbell 2611.07617"]
def ErdosPrimePowerCofactorExplicitDensitySandwich : Prop :=
  (1 / 1000000000000 : ℝ) ≤ Filter.liminf (fun x : ℝ ↦ (valueCount x : ℝ) / x) atTop ∧
    Filter.limsup (fun x : ℝ ↦ (valueCount x : ℝ) / x) atTop ≤ (17 / 30 : ℝ)

theorem erdosPrimePowerCofactorExplicitDensitySandwich_proved :
    ErdosPrimePowerCofactorExplicitDensitySandwich :=
  ⟨liminf_valueCount_div_ge, limsup_valueCount_div_le⟩

/-! ## Open questions -/

/-- **Existence of the Asymptotic Natural Density of Values of $w_1(n)$**
(Campbell `arXiv:2611.07617v1`, §4 *Conclusion*, following Campbell's negative resolution of
Erdős's 1980 / Guy B41 question whether $V(x) = o(x)$):
Does the limit $\lim_{x \to \infty} V(x) / x$ exist? -/
@[open_question, search_keys "Erdos B41" "natural density" "prime power cofactor sum" "A028236" "A066504" "Campbell 2611.07617"]
def ErdosPrimePowerCofactorNaturalDensityExists : Prop :=
  ∃ c : ℝ, Tendsto (fun x : ℝ ↦ (valueCount x : ℝ) / x) atTop (𝓝 c)

end TruthMines.ErdosPrimePowerCofactorValues
