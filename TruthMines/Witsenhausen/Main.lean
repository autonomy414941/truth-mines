module

public import TruthMines.Witsenhausen.Lower
public import TruthMines.Witsenhausen.Upper
public import TruthMines.Witsenhausen.Scale

/-!
# Sharp two-term asymptotics for Witsenhausen's original scaling

Let X be centered Gaussian of standard deviation σ and Z an independent
standard Gaussian. Write V(a,σ) for the infimum over Borel f,g of

    E[a (f(X) − X)² + (f(X) − g(f(X) + Z))²].

For a = k², kσ ≥ 1 and L = log(1/k) ≥ 1 we prove

    |V(k²,σ)/k² − (4 L/3 + log(2 L)/3)| ≤ 17.

This includes the original kσ = 1 counterexample regime. A more general
bound below displays the finite-width error for every σ > 0. No particular
form or regularity of an optimizer is assumed.

Witsenhausen, "A counterexample in stochastic optimum control"
(https://doi.org/10.1137/0306011), introduced the problem.
Grover, Park and Sahai (https://arxiv.org/abs/1003.0514) established
constant-factor bounds using lattice policies. Wu and Verdú
(https://www.stat.yale.edu/~yw562/reprints/wasswitz.cdc11.pdf) analyze
the signal-strength limits at fixed first-stage price. The small-price
asymptotics in Zhu (https://arxiv.org/abs/2609.18992) and Ganz
(https://hexagonmath.org/abs/2612.02440v1) hold for fixed σ.
Here an asymptotically optimal lattice has growing spacing and, along
the original curve, a growing number of levels per standard deviation.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real
open scoped ENNReal

namespace TruthMines.Witsenhausen

/-- Two-sided bounds at an arbitrary positive source standard deviation.
The parameter s is the logarithm of the inverse first-stage weight. -/
theorem value_bounds {σ a s : ℝ} (hσ : 0 < σ) (ha : 0 < a) (hs : 2 ≤ s)
    (he : s = log (1/a)) :
    ENNReal.ofReal (a * ((2*s + log s)/3 - 11 - (spacing s)^3 / (12*σ))) ≤ value a σ ∧
    value a σ ≤ ENNReal.ofReal (a * ((2*s + log s)/3 + 17)) := by
  obtain ⟨hl, hu⟩ := balance ha hs he
  have hd := (spacing_bounds hs).1
  have hx : (2*s + log s)/3 = (spacing s)^2 / 12 := by rw [spacing_sq hs]; ring
  rw [hx, value]
  constructor
  · refine le_iInf fun f => le_iInf fun hf => le_iInf fun g => le_iInf fun hg => ?_
    exact cost_lower hσ ha (by linarith : 1 ≤ spacing s) hl hf hg
  · obtain ⟨t, ht⟩ := lattice_upper σ ha hd hu
    have hm := lattice_measurable (spacing s) t
    exact iInf_le_of_le _ (iInf_le_of_le hm (iInf_le_of_le _ (iInf_le_of_le hm ht)))

/-- The optimal scalar cost with the usual squared coefficient k².
The additive error after division by k² is uniformly bounded, including
along the original curve σ = 1/k. Thus both unbounded terms are sharp. -/
theorem optimal_cost_asymptotic {k σ : ℝ} (hk : 0 < k) (hj : 1 ≤ k*σ)
    (hL : 1 ≤ log (1/k)) :
    value (k^2) σ ≠ ∞ ∧
    |(value (k^2) σ).toReal / k^2 - (4 * log (1/k) + log (2 * log (1/k))) / 3| ≤ 17 := by
  have hσ : 0 < σ := pos_of_mul_pos_right (by linarith : 0 < k*σ) hk.le
  let s := 2 * log (1/k)
  have hs : 2 ≤ s := by unfold s; linarith
  have he : s = log (1 / k^2) := by
    rw [← one_pow 2, ← div_pow, log_pow]
    simp [s]
  have ha : 0 < k^2 := by positivity
  have hb : (spacing s)^3 / (12*σ) ≤ 6 := by
    apply boundary ha hs he hσ
    rw [← mul_pow]; nlinarith
  obtain ⟨hl, hu⟩ := value_bounds hσ ha hs he
  have hv := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu
  refine ⟨hv, ?_⟩
  have hl' := (ENNReal.ofReal_le_iff_le_toReal hv).mp hl
  have hu' := (ENNReal.le_ofReal_iff_toReal_le hv
    (by have := log_nonneg (show 1 ≤ s by linarith); positivity)).mp hu
  rw [show 4 * log (1/k) = 2*s by unfold s; ring]
  change |(value (k^2) σ).toReal / k^2 - (2*s + log s)/3| ≤ 17
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ ha]
    linarith only [hl', mul_le_mul_of_nonneg_left hb ha.le]
  · rw [sub_le_iff_le_add, div_le_iff₀ ha]
    linarith only [hu']

end TruthMines.Witsenhausen
