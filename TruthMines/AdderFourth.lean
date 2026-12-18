module

public import TruthMines.AdderFourth.Regime2a
public import TruthMines.AdderFourth.Regime2
public import TruthMines.AdderFourth.Regime2c

/-!
# Gu's Conjecture 5.4 for four i.i.d. binary vector summands (`h = 4`)

Combines the verified kernel bounds across the `kernel3` regimes:
* `Regime2a`: `a ∈ [61/50, 4/3]` (`q ∈ [4, 61/11]`, quartic SOS + fixed-point affine certificate),
* `Regime2b`: `a ∈ [4/3, 3/2]` (`q ∈ [3, 4]`, quadratic/cubic Young + fixed-point affine certificate),
* `Regime2c`: `a ∈ [3/2, 17/10]` (`q ∈ [17/7, 3]`, 3-band curvature/Bernstein + fixed-point affine certificate),

yielding Gu's Conjecture 5.4 for `h = 4`, all dimensions `n ≥ 1`, and all `a ∈ [61/50, 17/10]`.
-/

@[expose] public section

namespace TruthMines.AdderFourth

open Core.InformationTheory Core.InformationTheory.BinaryAdder Core.Analysis.ReverseMinkowski ManyAdder

/-- **Gu's Conjecture 5.4 for `h = 4`, all dimensions `n ≥ 1`, and all orders `a ∈ [61/50, 17/10]`**:
for any distribution `p` on `{0, 1}ⁿ`, the Rényi entropy of order `a` of the sum of four i.i.d.
copies of `X ~ p` is maximized by the uniform distribution on `{0, 1}ⁿ`. -/
theorem uniform_maximizes_regime2 {n : ℕ} {a : ℝ}
    (ha_lo : (61 / 50 : ℝ) ≤ a) (ha_hi : a ≤ (17 / 10 : ℝ)) (p : Law (Word n)) :
    sumEntropy a (fun _ : Fin 4 ↦ p) ≤ sumEntropy a (fair 4 n) := by
  by_cases h1 : a ≤ (4 / 3 : ℝ)
  · exact Regime2a.uniform_maximizes_regime2a ha_lo h1 p
  · by_cases h2 : a ≤ (3 / 2 : ℝ)
    · exact Regime2b.uniform_maximizes_regime2b (le_of_not_ge h1) h2 p
    · exact Regime2c.uniform_maximizes_regime2c (le_of_not_ge h2) ha_hi p

end TruthMines.AdderFourth
