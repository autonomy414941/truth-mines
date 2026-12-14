import TruthMines.PadicQuarticArtinBounds.DyadicQuarticBound

/-!
# Named Questions for Dyadic Quartic Artin Bounds

Let `v₄(p)` denote the least integer such that every homogeneous quartic polynomial over `ℚ_[p]`
in `n > v₄(p)` variables admits a nontrivial `ℚ_[p]`-rational zero. Heath-Brown (2010) proved
`v₄(p) ≤ 312` for every odd prime `p ≥ 3` and `v₄(2) ≤ 9126`, and Dumke (2014) improved the
dyadic case to `v₄(2) ≤ 3191`, while Terjanian (1980) constructed an anisotropic dyadic quartic
form in `20` variables (`v₄(2) ≥ 20`).

This module records our formally verified bound `v₄(2) ≤ 2653`
(`DyadicQuarticArtinBound2653`, proved by `dyadic_quartic_artin_bound`), together with the open
dyadic thresholds `v₄(2) ≤ 312` (matching Heath-Brown's odd-prime bound) and `v₄(2) = 20`
(matching Terjanian's 20-variable lower bound).
-/

set_option autoImplicit false

namespace TruthMines.PadicQuarticArtinBounds

/-! ## Settled questions -/

/-- **Improved Dyadic Quartic Artin Bound (`v₄(2) ≤ 2653`)**:
Every homogeneous degree-4 polynomial `F : MvPolynomial (Fin n) ℚ_[2]` in `n > 2653` variables
over `ℚ_[2]` admits a nontrivial zero `x ≠ 0` with `MvPolynomial.eval x F = 0`, improving
Dumke's 2014 bound `v₄(2) ≤ 3191` by `538` variables. -/
def DyadicQuarticArtinBound2653 : Prop :=
  ∀ {n : ℕ}, 2653 < n →
    ∀ (F : MvPolynomial (Fin n) ℚ_[2]), F.IsHomogeneous 4 →
      ∃ x : Fin n → ℚ_[2], x ≠ 0 ∧ MvPolynomial.eval x F = 0

/-- Proof of `DyadicQuarticArtinBound2653` from `dyadic_quartic_artin_bound`. -/
theorem dyadicQuarticArtinBound2653_proved : DyadicQuarticArtinBound2653 :=
  fun hn F hF => dyadic_quartic_artin_bound hn F hF

/-! ## Open next questions in the vein -/

/-- **Odd-Prime Parity Threshold for Dyadic Quartics (`v₄(2) ≤ 312`)**:
Does every homogeneous degree-4 polynomial `F : MvPolynomial (Fin n) ℚ_[2]` in `n > 312`
variables admit a nontrivial zero over `ℚ_[2]`, matching Heath-Brown's odd-prime bound
`v₄(p) ≤ 312` (`p ≥ 3`)? -/
def DyadicQuarticArtinBound312Question : Prop :=
  ∀ {n : ℕ}, 312 < n →
    ∀ (F : MvPolynomial (Fin n) ℚ_[2]), F.IsHomogeneous 4 →
      ∃ x : Fin n → ℚ_[2], x ≠ 0 ∧ MvPolynomial.eval x F = 0

/-- **Sharp Terjanian Threshold for Dyadic Quartic Forms (`v₄(2) ≤ 20`)**:
Does every homogeneous degree-4 polynomial `F : MvPolynomial (Fin n) ℚ_[2]` in `n ≥ 21`
variables admit a nontrivial zero over `ℚ_[2]` (matching Terjanian's 1980 20-variable
counterexample)? -/
def DyadicQuarticTerjanianSharpQuestion : Prop :=
  ∀ {n : ℕ}, 20 < n →
    ∀ (F : MvPolynomial (Fin n) ℚ_[2]), F.IsHomogeneous 4 →
      ∃ x : Fin n → ℚ_[2], x ≠ 0 ∧ MvPolynomial.eval x F = 0

end TruthMines.PadicQuarticArtinBounds
