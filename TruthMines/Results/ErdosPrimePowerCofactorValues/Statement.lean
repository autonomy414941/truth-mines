module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.LiminfLimsup

/-!
# Statements for Erdős's Prime-Power Cofactor Sum `w_1(n)`

Defines the prime-power cofactor sum `primePowerCofactorSum`, its value set `valueSet`, and its
value-counting function `valueCount`, together with the settled explicit two-sided asymptotic
density claim `Claim.erdosPrimePowerCofactorExplicitDensitySandwich`.
-/

set_option autoImplicit false

@[expose] public section

open Filter

namespace TruthMines.Results.ErdosPrimePowerCofactorValues

/-- Erdős's prime-power cofactor sum `w_1(n) = ∑_{p ∈ primeFactors(n)} n / p^{v_p(n)}`,
taking `w_1(0) = w_1(1) = 0`. -/
noncomputable def primePowerCofactorSum (n : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors, n / p ^ (n.factorization p)

/-- The finite set `{w_1(n) : 1 ≤ n ≤ ⌊x⌋₊}` of values attained up to `x`. -/
noncomputable def valueSet (x : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊x⌋₊).image primePowerCofactorSum

/-- Erdős's value-counting function `V(x) = |{w_1(n) : 1 ≤ n ≤ x}|`. -/
noncomputable def valueCount (x : ℝ) : ℕ :=
  (valueSet x).card

/-- **Unconditional Explicit Positive Lower Density and Nontrivial Upper Density for `w_1(n)`**:
The value-counting function `V(x) = |{w_1(n) : 1 ≤ n ≤ x}|` satisfies both
`liminf_{x → ∞} V(x) / x ≥ 10⁻¹²` and `limsup_{x → ∞} V(x) / x ≤ 17 / 30`. -/
def Claim.erdosPrimePowerCofactorExplicitDensitySandwich : Prop :=
  (1 / 1000000000000 : ℝ) ≤ Filter.liminf (fun x : ℝ ↦ (valueCount x : ℝ) / x) atTop ∧
    Filter.limsup (fun x : ℝ ↦ (valueCount x : ℝ) / x) atTop ≤ (17 / 30 : ℝ)

end TruthMines.Results.ErdosPrimePowerCofactorValues
