module

public import TruthMines.Results.ZarembaHyperbinaryRadical.Statement

set_option autoImplicit false

/-!
# Open Frontier Questions for Zaremba's Conjecture

The three settled theorem suites live in `Statement.lean` and `Solution.lean`.
-/

@[expose] public section

namespace TruthMines.Results.ZarembaHyperbinaryRadical

/-- **Open Frontier — Zaremba's Strong Conjecture at Sharp Bound `5` (Zaremba 1972)**:
every integer `q ≥ 2` admits a coprime numerator `1 ≤ a < q` whose regular continued fraction
`a / q = [0; a₁, …, aᵣ]` has all partial quotients bounded by `5`. -/
def ZarembaStrongConjectureBoundFive : Prop :=
  ∀ q : ℕ, 2 ≤ q → ZarembaBounded q 5

/-- **Open Frontier — Hensley's `4`-Zaremba Conjecture Outside `{6, 54, 150}`**:
every integer `q ≥ 2` other than `6`, `54`, and `150` admits a coprime numerator `1 ≤ a < q` whose
regular continued fraction has all partial quotients bounded by `4`. -/
def HensleyFourZarembaConjecture : Prop :=
  ∀ q : ℕ, 2 ≤ q → q ≠ 6 → q ≠ 54 → q ≠ 150 → ZarembaBounded q 4

/-- **Open Frontier — Powers of `5` with Partial Quotients Bounded by `3`**:
every power `5 ^ n` (`n ≥ 1`) admits a coprime numerator `1 ≤ a < 5 ^ n` whose regular continued
fraction has all partial quotients bounded by `3` (sharpening Niederreiter's 1986 bound `4`, and
extending `zarembaBounded_five_dyadic_pow_three` from `n = 2 ^ N` to all `n ≥ 1`). -/
def PowersOfFiveBoundThreeConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → ZarembaBounded (5 ^ n) 3

end TruthMines.Results.ZarembaHyperbinaryRadical
