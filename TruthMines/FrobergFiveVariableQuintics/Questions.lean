import TruthMines.Frontier
import TruthMines.FrobergFiveVariableQuintics.FiveVariableQuinticTheorem

/-!
# Named Questions and Frontier for Fröberg's Conjecture in Five Variables

This module registers:

* Our unconditional pure-kernel resolution of **Fröberg's Conjecture for equal-degree quintics in
  five variables (`n = 5, d = 5`)** across **all** generator counts `r : ℕ` over every field `K` of
  characteristic `0` or `2` (`FrobergConjectureFiveVariableQuinticsCharZeroAndTwo`), including
  explicit nonempty principal Zariski-open loci `D(P_r) ⊆ 𝔸^{126r}_K` (`P_r ≠ 0`) for all `r ≥ 6`.
  Prior to this work, equal-degree instances of Fröberg's Conjecture in five variables were settled
  up to degree `d ≤ 4` (Fröberg–Hollman 1994 for `d ∈ {2, 3}`; Nicklasson 2017, `arXiv:1502.06762`,
  for `(n, d) = (5, 4)`), while four-variable quintics/septics (`arXiv:2608.24797`) and general
  `n = 4` (`hexagon:2612.00504v3`) were settled in 2026, making `(n, d) = (5, 5)` the first open
  equal-degree slice in five variables.
* Our characteristic-free **Koszul Second-Syzygy Fröberg Lexicographic Lower Bound** for
  five-variable quintics (`r ≥ 6`, arbitrary field characteristic `char(K) ≥ 0`), together with
  characteristic-free attainment in the complete-intersection (`0 ≤ r ≤ 5`) and full-span
  (`r ≥ 126`) regimes.
* The remaining open frontier questions for odd positive characteristic `char(K) = p ≥ 3` on
  `6 ≤ r ≤ 125` and for five-variable equal-degree sextics `(n, d) = (5, 6)`.
-/

set_option autoImplicit false

namespace TruthMines.FrobergFiveVariableQuintics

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
@[open_question, search_keys "Froberg conjecture" "Hilbert series" "generic forms" "five variables" "quintics" "1502.06762" "2608.24797"]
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

/-- Unconditional pure-kernel proof of `FrobergConjectureFiveVariableQuinticsCharZeroAndTwo`. -/
theorem frobergConjectureFiveVariableQuinticsCharZeroAndTwo_proved :
    FrobergConjectureFiveVariableQuinticsCharZeroAndTwo :=
  ⟨fun K _ hchar r => exists_five_variable_quintic_froberg_witness (K := K) hchar r,
   fun K _ hchar _ hr => froberg_conjecture_five_variable_quintics_zariski_open (K := K) hchar hr⟩

/-- **Characteristic-Free Fröberg Lexicographic Lower Bound and Boundary Attainment for
Five-Variable Quintics**:
over **every** field `K` of arbitrary characteristic `char(K) ≥ 0`:
1. For every `r ≥ 6`, every homogeneous quintic `r`-tuple `F` in `K[X_0, ..., X_4]` satisfies
   Fröberg's lexicographic lower bound: at the first degree `j` where `quotientHilbertFunc F` could
   deviate from `frobergPredictedHilbert 5 5 r`, `frobergPredictedHilbert 5 5 r j ≤ quotientHilbertFunc F j`.
2. For every `0 ≤ r ≤ 5` and every `r ≥ 126`, there exists a homogeneous quintic `r`-tuple in
   `K[X_0, ..., X_4]` attaining `frobergPredictedHilbert 5 5 r` in every degree `j : ℕ`. -/
@[open_question, search_keys "Froberg lexicographic inequality" "Koszul syzygies" "five variables" "quintics" "arbitrary characteristic"]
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

/-- Unconditional pure-kernel proof of `FrobergLexicographicBoundAndBoundaryQuinticsAllChar`. -/
theorem frobergLexicographicBoundAndBoundaryQuinticsAllChar_proved :
    FrobergLexicographicBoundAndBoundaryQuinticsAllChar := by
  refine ⟨?_, ?_⟩
  · intro K _ r hr F hF j hprev
    exact froberg_lex_lower_bound_five_quintics hr F hF hprev
  · intro K _ r hbound
    exact hbound.elim (exists_quintic_witness_of_le_five K)
      (exists_quintic_witness_of_ge_126 K)

/-! ## Open questions -/

/-- **Fröberg's Conjecture for Five-Variable Quintics in Odd Positive Characteristic
(`char(K) = p ≥ 3`, `6 ≤ r ≤ 125`)**:
does every field `K` of odd prime characteristic `ringChar K ≥ 3` also admit, for each
`6 ≤ r ≤ 125`, an `r`-tuple of homogeneous quintics in `K[X_0, ..., X_4]` attaining
`frobergPredictedHilbert 5 5 r` in every degree `j : ℕ`? -/
@[open_question, search_keys "Froberg conjecture" "positive characteristic" "five variables" "quintics" "Hilbert function"]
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
@[open_question, search_keys "Froberg conjecture" "five variables" "sextics" "equal degree" "Hilbert series" "generic forms"]
def FrobergConjectureFiveVariableSexticsCharZero : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (r : ℕ),
    ∃ F : Fin r → MvPolynomial (Fin 5) K,
      (∀ i, (F i).IsHomogeneous 6) ∧
      ∀ j : ℕ, quotientHilbertFunc F j = frobergPredictedHilbert 5 6 r j

end TruthMines.FrobergFiveVariableQuintics
