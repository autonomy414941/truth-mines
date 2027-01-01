module

public import TruthMines.Core.Algebra.ArtinianMinorEngine.GradedDefinitions

/-!
# Fröberg's Conjecture for Five-Variable Quintics — Statements

Formal definitions, settled claims, and open frontier questions for Fröberg's Conjecture on
equal-degree quintics in five variables (`n = 5, d = 5`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.FrobergFiveVariableQuintics

open TruthMines.Core.Algebra.ArtinianMinorEngine
open MvPolynomial Module
open scoped BigOperators

noncomputable section

/-- The exponent enumeration in the fixed 5-variable coefficient space. -/
abbrev homogExponents5 (j : ℕ) := exps 5 j

theorem mem_homogExponents5 {j : ℕ} (e : Fin 5 →₀ ℕ) :
    e ∈ homogExponents5 j ↔ e.degree = j := mem_exps e

/-- The fixed-variable homogeneous polynomial space. -/
abbrev HomogSpace (K : Type*) [CommSemiring K] (j : ℕ) := Piece 5 K j

/-- Degree-`j` part of the generated ideal. -/
abbrev idealHomogSubmodule {K : Type*} [Field K] {r : ℕ}
    (F : Fin r → MvPolynomial (Fin 5) K) (j : ℕ) := part F j

/-- The graded quotient Hilbert function. -/
abbrev quotientHilbertFunc {K : Type*} [Field K] {r : ℕ}
    (F : Fin r → MvPolynomial (Fin 5) K) (j : ℕ) := hilbert F j

/-- Type of degree-`5` monomials in `5` variables (`Fintype` of cardinality `126`). -/
abbrev QuinticMonomial : Type := DegreeMonomial 5 5

/-- Irreducible degree-`5` exponent finset wrapper keeping `tupleSumFinset 5 5` opaque in `whnf`. -/
@[irreducible] def quinticExpFinset : Finset (Fin 5 →₀ ℕ) := homogExponents5 5

theorem mem_quinticExpFinset (d : Fin 5 →₀ ℕ) : d ∈ quinticExpFinset ↔ d.degree = 5 := by
  unfold quinticExpFinset
  exact mem_homogExponents5 d

/-- Homogeneous quintic `r`-tuple parameterized by `c : Fin r × QuinticMonomial → R`. -/
def quinticTupleOfCoeffs {R : Type*} [CommSemiring R] {r : ℕ}
    (c : Fin r × QuinticMonomial → R) : Fin r → MvPolynomial (Fin 5) R :=
  degreeTupleOfCoeffs quinticExpFinset mem_quinticExpFinset c

end

/-! ## Settled questions -/

/-- **Fröberg's Conjecture for Equal-Degree Quintics in Five Variables (`n = 5, d = 5`,
Characteristic `0` and `2`, All Generator Counts `r ≥ 0`)**:
over every field `K` of characteristic `0` or `2`:
1. For **every** `r : ℕ`, there exists an `r`-tuple `F` of homogeneous degree-`5` forms in
   `K[X_0, ..., X_4]` whose graded quotient Hilbert function `dim_K (S / I)_j` equals Fröberg's
   predicted truncated power series coefficient `[(1 - t^5)^r / (1 - t)^5]_+` in every degree `j`.
2. For **every** `r ≥ 6`, there exists a nonzero polynomial
   `P ∈ K[c_{i, m}]` (`P ≠ 0`) on the `126r`-dimensional coefficient space of `r`-tuples of
   five-variable quintics such that every tuple `c` in the principal Zariski-open locus `P(c) ≠ 0`
   attains Fröberg's predicted Hilbert function in every degree `j : ℕ`. -/
def FrobergConjectureFiveVariableQuinticsCharZeroAndTwo : Prop :=
  (∀ (K : Type) [Field K], (CharZero K ∨ ringChar K = 2) →
    ∀ r : ℕ, ∃ F : Fin r → MvPolynomial (Fin 5) K,
      (∀ i, (F i).IsHomogeneous 5) ∧
      ∀ j : ℕ, quotientHilbertFunc F j = frobergPredictedHilbert 5 5 r j) ∧
  (∀ (K : Type) [Field K], (CharZero K ∨ ringChar K = 2) →
    ∀ r : ℕ, 6 ≤ r →
      ∃ P : MvPolynomial (Fin r × QuinticMonomial) K,
        P ≠ 0 ∧
        ∀ c : Fin r × QuinticMonomial → K,
          MvPolynomial.eval c P ≠ 0 →
          ∀ j : ℕ,
            quotientHilbertFunc (quinticTupleOfCoeffs c) j =
              frobergPredictedHilbert 5 5 r j)

/-- **Characteristic-Free Fröberg Lexicographic Lower Bound and Boundary Attainment for
Five-Variable Quintics**:
over **every** field `K` of arbitrary characteristic `char(K) ≥ 0`:
1. For every `r ≥ 6`, every homogeneous quintic `r`-tuple `F` in `K[X_0, ..., X_4]` satisfies
   Fröberg's lexicographic lower bound: at the first degree `j` where `quotientHilbertFunc F` could
   deviate from `frobergPredictedHilbert 5 5 r`, `frobergPredictedHilbert 5 5 r j ≤ quotientHilbertFunc F j`.
2. For every `0 ≤ r ≤ 5` and every `r ≥ 126`, there exists a homogeneous quintic `r`-tuple in
   `K[X_0, ..., X_4]` attaining `frobergPredictedHilbert 5 5 r` in every degree `j : ℕ`. -/
def FrobergLexicographicBoundAndBoundaryQuinticsAllChar : Prop :=
  (∀ (K : Type) [Field K] (r : ℕ), 6 ≤ r →
    ∀ (F : Fin r → MvPolynomial (Fin 5) K), (∀ i, (F i).IsHomogeneous 5) →
      ∀ j : ℕ,
        (∀ m < j, quotientHilbertFunc F m = frobergPredictedHilbert 5 5 r m) →
        frobergPredictedHilbert 5 5 r j ≤ quotientHilbertFunc F j) ∧
  (∀ (K : Type) [Field K] (r : ℕ), (r ≤ 5 ∨ 126 ≤ r) →
    ∃ F : Fin r → MvPolynomial (Fin 5) K,
      (∀ i, (F i).IsHomogeneous 5) ∧
      ∀ j : ℕ, quotientHilbertFunc F j = frobergPredictedHilbert 5 5 r j)

/-! ## Open questions -/

/-- **Fröberg's Conjecture for Five-Variable Quintics in Odd Positive Characteristic
(`char(K) = p ≥ 3`, `6 ≤ r ≤ 125`)**:
does every field `K` of odd prime characteristic `ringChar K ≥ 3` also admit, for each
`6 ≤ r ≤ 125`, an `r`-tuple of homogeneous quintics in `K[X_0, ..., X_4]` attaining
`frobergPredictedHilbert 5 5 r` in every degree `j : ℕ`? -/
def FrobergConjectureFiveVariableQuinticsOddPositiveChar : Prop :=
  ∀ (K : Type) [Field K], 3 ≤ ringChar K →
    ∀ r : ℕ, 6 ≤ r → r ≤ 125 →
      ∃ F : Fin r → MvPolynomial (Fin 5) K,
        (∀ i, (F i).IsHomogeneous 5) ∧
        ∀ j : ℕ, quotientHilbertFunc F j = frobergPredictedHilbert 5 5 r j

/-- **Fröberg's Conjecture for Equal-Degree Sextics in Five Variables (`n = 5, d = 6`,
Characteristic Zero)**:
with `(n, d) = (5, 5)` settled in characteristic zero above, `(n, d) = (5, 6)` becomes the first
remaining open equal-degree slice of Fröberg's Conjecture in five variables. -/
def FrobergConjectureFiveVariableSexticsCharZero : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (r : ℕ),
    ∃ F : Fin r → MvPolynomial (Fin 5) K,
      (∀ i, (F i).IsHomogeneous 6) ∧
      ∀ j : ℕ, quotientHilbertFunc F j = frobergPredictedHilbert 5 6 r j

end TruthMines.FrobergFiveVariableQuintics

namespace TruthMines.Results.FrobergFiveVariableQuintics.Claim

open TruthMines.FrobergFiveVariableQuintics

def frobergConjectureFiveVariableQuinticsCharZeroAndTwo : Prop :=
  FrobergConjectureFiveVariableQuinticsCharZeroAndTwo

def frobergLexicographicBoundAndBoundaryQuinticsAllChar : Prop :=
  FrobergLexicographicBoundAndBoundaryQuinticsAllChar

end TruthMines.Results.FrobergFiveVariableQuintics.Claim
