module

public import TruthMines.Core.NumberTheory.AbcCounting.PrimeWordCollisions
public import Mathlib.Tactic.FunProp

/-!
# Comparing the logarithmic height and radical saving

The construction gives a free nonnegative cost `K`. The shared AM–GM estimate
`compare_saving_with_factor` in `TruthMines.Core.NumberTheory.AbcCounting.PrimeWordCollisions`
optimizes over this parameter without estimating the selected cost level; here we instantiate it
with the logistic height prefactor `factor ε = (1 + ε) * exp (4 * ε - 1)`. All logarithms are
natural.
-/

@[expose] public section

open Filter Real TruthMines.Core.NumberTheory.AbcCounting.PrimeWords
open scoped Topology
noncomputable section

namespace TruthMines.Results.ExceptionalAbc

variable {κ ε X H G K n : ℝ}

/-- The slack tends to zero with ε. -/
theorem choose_slack (hκ : 0 < κ) (hlt : κ < 4 * √(exp 1)) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 4 ∧
      κ^2 * (1 + ε) * exp (4 * ε - 1) < 4 * (2 - ε)^2 * (1 - ε) := by
  let f := fun ε : ℝ => κ^2 * (1 + ε) * exp (4 * ε - 1)
  let g := fun ε : ℝ => 4 * (2 - ε)^2 * (1 - ε)
  have hf : ContinuousAt f 0 := by unfold f; fun_prop
  have hg : ContinuousAt g 0 := by unfold g; fun_prop
  have h₀ : f 0 < g 0 := by
    have h₁ : κ^2 < 16 * exp 1 := by
      have h₂ : κ^2 < (4 * √(exp 1))^2 := by gcongr
      rw [mul_pow, sq_sqrt (exp_pos _).le] at h₂
      linarith
    simp only [f, g, add_zero, mul_one, mul_zero, sub_zero, zero_sub, exp_neg]
    rw [← div_eq_mul_inv, div_lt_iff₀ (exp_pos _)]
    linarith
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Set.Ioi (0 : ℝ) := self_mem_nhdsWithin
  have hall : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε < 1 / 4 ∧ f ε < g ε := by
    filter_upwards [hpos, (hf.eventually_lt hg h₀).filter_mono nhdsWithin_le_nhds,
      (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 4)).filter_mono nhdsWithin_le_nhds]
      with ε he hfg he'
    exact ⟨he, he', hfg⟩
  exact hall.exists

/-- Constant prefactor in the upper bound for logarithmic height. -/
def factor (ε : ℝ) := (1 + ε) * exp (4 * ε - 1)

lemma factor_pos (hε : 0 < ε) : 0 < factor ε := by
  unfold factor
  positivity

/-- Convert the cost and prime bounds to the exceptional-triple constant. -/
theorem compare_saving (hκ : 0 < κ) (hε : 0 < ε) (he : ε < 1 / 4)
    (hc : κ^2 * factor ε < 4 * (2 - ε)^2 * (1 - ε))
    (hx : 0 < X) (hl : 0 < log X) (hG : (1 - ε) * X < G * log X)
    (hn : (1 - ε) * X ≤ n * (log X)^2) (hk : ε * n ≤ K) (hK : 0 < K)
    (hj : log (log X) - log (factor ε * ε * (1 - ε)) ≤ ε * log X)
    (hH : 0 < H) (hlog : 2 ≤ log H) (hB : H ≤ factor ε * X * K * log X) :
    κ * √H / log H < G + K :=
  compare_saving_with_factor (factor_pos hε) hκ hε he hc hx hl hG hn hk hK hj hH hlog hB

end TruthMines.Results.ExceptionalAbc
