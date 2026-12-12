import TruthMines.Frontier
import TruthMines.BunyakovskyConjecture.SieveParityAndBatemanHornBarriers

/-!
# Named Questions and Frontier for Bunyakovsky's Conjecture

Registers in `#frontier`:
1. **Open**: `BunyakovskyConjecture` (Viktor Bunyakovsky, 1857) — every admissible integer
   polynomial takes infinitely many prime values.
2. **Open**: `LandauFourthProblem` (Edmund Landau, 1912) — `n^2 + 1` takes infinitely many prime
   values.
3. **Settled**: Equivalence between `NoFixedPrimeDivisor` and the finite `(d + 1)`-point GCD
   condition (`noFixedPrimeDivisor_iff_gcd_range_eq_one`), unconditional degree-1 Bunyakovsky
   (`dirichlet_linear_bunyakovsky`), Euler `n^2 + n + 41` primality for `n < 40`
   (`eulerPrimePoly_prime_lt_forty`), and Bateman–Horn local Euler factor positivity
   (`batemanHorn_localFactor_pos`).
-/

set_option autoImplicit false

namespace TruthMines.BunyakovskyConjecture

/-! ## Open questions -/

/-- **Bunyakovsky's Conjecture (1857)**:
Every non-constant integer polynomial `f : Polynomial ℤ` with positive leading coefficient,
irreducible over `ℤ`, and with no fixed prime divisor takes infinitely many positive prime values
`f(n)` at non-negative integers `n`. -/
@[open_question, search_keys "Bunyakovsky conjecture" "prime values of polynomials" "no fixed prime divisor"]
def OpenBunyakovskyConjecture : Prop :=
  BunyakovskyConjecture

/-- **Landau's Fourth Problem (1912)**:
There are infinitely many primes of the form `n^2 + 1` for non-negative integers `n`. -/
@[open_question, search_keys "Landau's fourth problem" "primes of the form n^2 + 1" "quadratic primes"]
def LandauFourthProblem : Prop :=
  InfinitelyManyPrimeValues xSqPlusOnePoly

/-! ## Settled questions -/

/-- **Finite `(d + 1)`-Point GCD Criterion**:
For any non-zero `f : Polynomial ℤ` of degree `d`, `NoFixedPrimeDivisor f` holds if and only if
`gcd_{0 ≤ k ≤ d} |f(k)| = 1`. -/
@[open_question, search_keys "Bunyakovsky fixed prime divisor" "d+1 point gcd criterion"]
def FinitePointGcdCriterion : Prop :=
  ∀ f : Polynomial ℤ, f ≠ 0 →
    (NoFixedPrimeDivisor f ↔
      (Finset.range (f.natDegree + 1)).gcd (fun k : ℕ => (f.eval (k : ℤ)).natAbs) = 1)

theorem finitePointGcdCriterion_proved : FinitePointGcdCriterion :=
  fun _ hf => noFixedPrimeDivisor_iff_gcd_range_eq_one hf

/-- **Unconditional Linear Bunyakovsky (Dirichlet's Theorem)**:
Every admissible linear polynomial `a * X + b` (`a > 0`, `gcd(a, b) = 1`) takes infinitely many
prime values. -/
@[open_question, search_keys "Dirichlet theorem arithmetic progressions" "linear Bunyakovsky"]
def LinearBunyakovskyTheorem : Prop :=
  ∀ a b : ℤ, 0 < a → Nat.Coprime a.natAbs b.natAbs → InfinitelyManyPrimeValues (linearPoly a b)

theorem linearBunyakovskyTheorem_proved : LinearBunyakovskyTheorem :=
  fun _ _ ha hcop => dirichlet_linear_bunyakovsky ha hcop

/-- **Bateman–Horn Local Euler Factor Positivity**:
Under `NoFixedPrimeDivisor f`, the local Euler factor `1 - ω_f(p)/p` is strictly positive for
every prime `p`. -/
@[open_question, search_keys "Bateman-Horn conjecture" "local Euler factor positivity"]
def BatemanHornLocalPositivity : Prop :=
  ∀ f : Polynomial ℤ, NoFixedPrimeDivisor f → ∀ p : ℕ, (hp : p.Prime) →
    have : NeZero p := ⟨hp.ne_zero⟩
    0 < (1 : ℝ) - (localRootCount f p : ℝ) / (p : ℝ)

theorem batemanHornLocalPositivity_proved : BatemanHornLocalPositivity :=
  fun _ hf _ hp => batemanHorn_localFactor_pos hf hp

end TruthMines.BunyakovskyConjecture
