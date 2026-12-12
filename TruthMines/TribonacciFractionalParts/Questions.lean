import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Order.Filter.AtTopBot.Basic
import TruthMines.Frontier
import TruthMines.TribonacciFractionalParts.FractionalPartAsymptotics

/-!
# Cloitre's §7 Tribonacci Fractional-Part Open Problem and `(0, 2 n / 5]` Reduction

Records Benoît Cloitre's open question on Tribonacci fractional-part ratio sums
(`arXiv:2607.20960v1`, §7, p. 11: *"It remains open whether `𝒯(n) = n / 2 + o(n)`"*) together with
its equivalent reduction (`cloitreTribonacci_lower_2_div_5_iff`) to the lower two-fifths range
`1 ≤ k ≤ ⌊2 n / 5⌋`.
-/

set_option autoImplicit false

namespace TruthMines.TribonacciFractionalParts

open TruthMines Filter Topology

/-- **Cloitre's §7 Tribonacci Fractional-Part Density Problem**
(`arXiv:2607.20960v1`, §7, p. 11):
Does `𝒯(n) = ∑_{1 ≤ k ≤ n} {T_n / T_k}` satisfy `𝒯(n) = (1 / 2) n + o(n)` as `n → ∞`? -/
@[open_question, search_keys "Benoit Cloitre" "2607.20960" "Tribonacci fractional parts" "companion matrix"]
def cloitreTribonacciHalfDensityConjecture : Prop :=
  Asymptotics.IsLittleO Filter.atTop
    (fun n : ℕ => tribonacciFractSum n - (1 / 2 : ℝ) * (n : ℝ))
    (fun n : ℕ => (n : ℝ))

/-- **Equivalent `(0, 2 n / 5]` Range Reduction of Cloitre's §7 Tribonacci Problem**:
Because `(1 / n) ∑_{⌊2 n / 5⌋ < k ≤ n} {T_n / T_k} → 3 / 10` unconditionally
(`tribonacciFractSum_above_2_div_5_tendsto`), Cloitre's question `𝒯(n) = (1 / 2) n + o(n)` is
equivalent to `(1 / n) ∑_{1 ≤ k ≤ ⌊2 n / 5⌋} {T_n / T_k} → 1 / 5`. -/
theorem cloitreTribonacci_lower_2_div_5_iff :
    cloitreTribonacciHalfDensityConjecture ↔
      Tendsto
        (fun n : ℕ =>
          ((Finset.Icc 1 (2 * n / 5)).sum
            (fun k => Int.fract ((tribonacciFwd n : ℝ) / (tribonacciFwd k : ℝ)))) / (n : ℝ))
        atTop (nhds (1 / 5 : ℝ)) :=
  tribonacciFractSum_lower_2_div_5_reduction

end TruthMines.TribonacciFractionalParts
