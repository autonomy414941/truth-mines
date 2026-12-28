module

public import TruthMines.Results.ZarembaHyperbinaryRadical.Statement

set_option autoImplicit false

/-!
# Statements for Hensley's Sharp `4`-Zaremba Bound on `5`-Smooth Cones and Composite Powers

States the exact three-parameter `5`-smooth cone characterization, the exact two-parameter
`{2, 3}`-cone characterization, and the combined composite power sequence theorem (`6^n`, `10^n`,
`2 · 10^n`, `12^n`, `18^n`, `20^n`) with sharpness certificates (`¬ ZarembaBounded (6^3) 3` and
`¬ ZarembaBounded 20 3`).
-/

@[expose] public section

namespace TruthMines.Results.ZarembaFourPowers

open TruthMines.Results.ZarembaHyperbinaryRadical

/-- **Exact Three-Parameter `5`-Smooth Cone `4`-Zaremba Characterization**: for all `a, b, c : ℕ`
with `1 ≤ a + b + c`, `b + c ≤ 2 * a + 4`, and `b &&& c = 0`,
`ZarembaBounded (2 ^ a * 3 ^ b * 5 ^ c) 4 ↔
  ¬ (a = 1 ∧ b = 1 ∧ c = 0) ∧ ¬ (a = 1 ∧ b = 3 ∧ c = 0) ∧ ¬ (a = 1 ∧ b = 1 ∧ c = 2)`,
improving Shulga (*Bull. London Math. Soc.* 2024, Theorem 1.2) on three-prime `5`-smooth
denominators from `29` to Hensley's optimal bound `4` and identifying `{6, 54, 150}` as the exact
three counterexamples. -/
def Claim.zarembaBounded_five_smooth_cone_four_iff : Prop :=
  ∀ {a b c : ℕ},
    1 ≤ a + b + c → b + c ≤ 2 * a + 4 → b &&& c = 0 →
    (ZarembaBounded (2 ^ a * 3 ^ b * 5 ^ c) 4 ↔
      ¬ (a = 1 ∧ b = 1 ∧ c = 0) ∧
      ¬ (a = 1 ∧ b = 3 ∧ c = 0) ∧
      ¬ (a = 1 ∧ b = 1 ∧ c = 2))

/-- **Exact Two-Parameter Cone `4`-Zaremba Characterization for `2^a · 3^b`**: for all `a, b : ℕ`
with `1 ≤ a + b` and `b ≤ 2 * a + 4`,
`ZarembaBounded (2 ^ a * 3 ^ b) 4 ↔ ¬ (a = 1 ∧ b = 1) ∧ ¬ (a = 1 ∧ b = 3)`,
improving Shulga (*Bull. London Math. Soc.* 2024, Corollary 1.4) from `5` to Hensley's optimal
bound `4` across the cone `b ≤ 2 a + 4` and identifying `6 = 2 · 3` and `54 = 2 · 3^3` as the
exact two counterexamples. -/
def Claim.zarembaBounded_two_pow_mul_three_pow_four_cone_iff : Prop :=
  ∀ {a b : ℕ},
    1 ≤ a + b → b ≤ 2 * a + 4 →
    (ZarembaBounded (2 ^ a * 3 ^ b) 4 ↔ ¬ (a = 1 ∧ b = 1) ∧ ¬ (a = 1 ∧ b = 3))

/-- **Combined Sharp `4`-Zaremba Theorem for Composite Power Sequences**: simultaneous bound-`4`
bounds across `6^n`, `10^n`, `2 · 10^n`, `12^n`, `18^n`, and `20^n`, together with the direct
uniform-optimality certificates `¬ ZarembaBounded (6 ^ 3) 3` and `¬ ZarembaBounded 20 3`. -/
def Claim.hensley_four_zaremba_composite_powers : Prop :=
  (∀ n : ℕ, 1 ≤ n → (ZarembaBounded (6 ^ n) 4 ↔ 2 ≤ n)) ∧
  (∀ n : ℕ, 1 ≤ n → ZarembaBounded (10 ^ n) 4) ∧
  (∀ n : ℕ, ZarembaBounded (2 * 10 ^ n) 4) ∧
  (∀ n : ℕ, 1 ≤ n → ZarembaBounded (12 ^ n) 4) ∧
  (∀ n : ℕ, 1 ≤ n → ZarembaBounded (18 ^ n) 4) ∧
  (∀ n : ℕ, 1 ≤ n → ZarembaBounded (20 ^ n) 4) ∧
  ¬ ZarembaBounded (6 ^ 3) 3 ∧
  ¬ ZarembaBounded 20 3

end TruthMines.Results.ZarembaFourPowers
