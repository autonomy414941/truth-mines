import TruthMines.Frontier
import TruthMines.FrobergSixVariableQuartics.SixVariableQuarticTheorem

/-!
# Named Questions and Frontier for Fröberg's Conjecture on Six-Variable Quartics

This module registers:

* Our unconditional pure-kernel resolution of **Fröberg's Conjecture for equal-degree quartics in
  six variables (`n = 6, d = 4`)** across **all** generator counts `r : ℕ` over every field `K` of
  characteristic `0` or `2` (`FrobergConjectureSixVariableQuarticsCharZeroAndTwo`), in the strengthened
  **universal nested `{0, 1}` flag** form (one single sequence of `{0, 1}` homogeneous quartics whose
  every `r`-prefix simultaneously attains Fröberg's predicted Hilbert function for all `r : ℕ`)
  together with explicit nonempty principal Zariski-open loci `D(P_r) ⊆ 𝔸^{126r}_K` (`P_r ≠ 0`)
  for all `r ≥ 7`. Prior to this work, equal-degree instances of Fröberg's Conjecture in six
  variables were settled only for quadrics `d = 2` and cubics `d = 3` (Fröberg–Hollman 1994, who
  proved `d = 2` for `n ≤ 11` and `d = 3` for `n ≤ 8`), while equal-degree quartics `d = 4` were
  settled up to `n ≤ 5` (Nicklasson 2017, `arXiv:1502.06762`, Corollary 2 for `(n, d) = (5, 4)`,
  with Corollary 1 covering only the top `6` counts `121 ≤ r ≤ 126` at `(6, 4)` and Stanley 1980
  covering `r = 7` in characteristic zero), making `(n, d) = (6, 4)` the first open equal-degree
  slice in six variables and the first open equal-degree quartic slice.
* Our characteristic-free **Koszul Second-Syzygy Fröberg Lexicographic Lower Bound** for
  six-variable quartics (`r ≥ 7`, arbitrary field characteristic `char(K) ≥ 0`), together with
  characteristic-free attainment in the complete-intersection (`0 ≤ r ≤ 6`) and full-span
  (`r ≥ 126`) regimes.
* The remaining open frontier questions for odd positive characteristic `char(K) = p ≥ 3` on
  `7 ≤ r ≤ 125` and for six-variable equal-degree quintics `(n, d) = (6, 5)`.
-/

set_option autoImplicit false

namespace TruthMines.FrobergSixVariableQuartics

/-! ## Settled questions -/

/-- **Fröberg's Conjecture for Equal-Degree Quartics in Six Variables (`n = 6, d = 4`,
Characteristic `0` and `2`, Universal Nested Flag & Principal Zariski-Open Loci for All `r ≥ 0`)**:
over every field `K` of characteristic `0` or `2`:
1. There exists a single sequence `Φ : ℕ → MvPolynomial (Fin 6) K` of homogeneous degree-`4` forms
   such that for **every** `r : ℕ`, the `r`-prefix `(Φ 0, ..., Φ (r - 1))` has graded quotient
   Hilbert function `dim_K (S / I)_j` identically equal to Fröberg's predicted truncated power-series
   coefficient `[(1 - t^4)^r / (1 - t)^6]_+` in every degree `j : ℕ`.
2. For **every** `r ≥ 7`, there exists a nonzero polynomial
   `P ∈ K[c_{i, m}]` (`P ≠ 0`) on the `126r`-dimensional coefficient space of `r`-tuples of
   six-variable quartics such that every tuple `c` in the principal Zariski-open locus `P(c) ≠ 0`
   attains Fröberg's predicted Hilbert function in every degree `j : ℕ`. -/
@[open_question, search_keys "Froberg conjecture" "Hilbert series" "generic forms" "six variables" "quartics" "1502.06762" "2605.03872"]
def FrobergConjectureSixVariableQuarticsCharZeroAndTwo : Prop :=
  (∀ (K : Type) [Field K], (CharZero K ∨ ringChar K = 2) →
    ∃ Φ : ℕ → MvPolynomial (Fin 6) K,
      (∀ k : ℕ, (Φ k).IsHomogeneous 4) ∧
      ∀ (r j : ℕ),
        quotientHilbertFunc (fun i : Fin r => Φ i.1) j =
          frobergPredictedHilbert 6 4 r j) ∧
  (∀ (K : Type) [Field K], (CharZero K ∨ ringChar K = 2) →
    ∀ r : ℕ, 7 ≤ r →
      ∃ P : MvPolynomial (Fin r × QuarticMonomial) K,
        P ≠ 0 ∧
        ∀ c : Fin r × QuarticMonomial → K,
          MvPolynomial.eval c P ≠ 0 →
          ∀ j : ℕ,
            quotientHilbertFunc (quarticTupleOfCoeffs c) j =
              frobergPredictedHilbert 6 4 r j)

/-- Unconditional pure-kernel proof of `FrobergConjectureSixVariableQuarticsCharZeroAndTwo`. -/
theorem frobergConjectureSixVariableQuarticsCharZeroAndTwo_proved :
    FrobergConjectureSixVariableQuarticsCharZeroAndTwo :=
  ⟨fun K _ hchar =>
    ⟨universalSixQuarticFlag K,
     universalSixQuarticFlag_isHomogeneous K,
     universalSixQuarticFlag_quotientHilbertFunc hchar⟩,
   fun K _ hchar _ hr => froberg_conjecture_six_variable_quartics_zariski_open (K := K) hchar hr⟩

/-- **Characteristic-Free Fröberg Lexicographic Lower Bound and Boundary Attainment for
Six-Variable Quartics**:
over **every** field `K` of arbitrary characteristic `char(K) ≥ 0`:
1. For every `r ≥ 7`, every homogeneous quartic `r`-tuple `F` in `K[X_0, ..., X_5]` satisfies
   Fröberg's lexicographic lower bound: at the first degree `j` where `quotientHilbertFunc F` could
   deviate from `frobergPredictedHilbert 6 4 r`, `frobergPredictedHilbert 6 4 r j ≤ quotientHilbertFunc F j`.
2. For every `0 ≤ r ≤ 6` and every `r ≥ 126`, there exists a homogeneous quartic `r`-tuple in
   `K[X_0, ..., X_5]` attaining `frobergPredictedHilbert 6 4 r` in every degree `j : ℕ`. -/
@[open_question, search_keys "Froberg lexicographic inequality" "Koszul syzygies" "six variables" "quartics" "arbitrary characteristic"]
def FrobergLexicographicBoundAndBoundaryQuarticsAllChar : Prop :=
  (∀ (K : Type) [Field K] (r : ℕ), 7 ≤ r →
    ∀ (F : Fin r → MvPolynomial (Fin 6) K), (∀ i, (F i).IsHomogeneous 4) →
      ∀ j : ℕ,
        (∀ m < j, quotientHilbertFunc F m = frobergPredictedHilbert 6 4 r m) →
        frobergPredictedHilbert 6 4 r j ≤ quotientHilbertFunc F j) ∧
  (∀ (K : Type) [Field K] (r : ℕ), (r ≤ 6 ∨ 126 ≤ r) →
    ∃ F : Fin r → MvPolynomial (Fin 6) K,
      (∀ i, (F i).IsHomogeneous 4) ∧
      ∀ j : ℕ, quotientHilbertFunc F j = frobergPredictedHilbert 6 4 r j)

/-- Unconditional pure-kernel proof of `FrobergLexicographicBoundAndBoundaryQuarticsAllChar`. -/
theorem frobergLexicographicBoundAndBoundaryQuarticsAllChar_proved :
    FrobergLexicographicBoundAndBoundaryQuarticsAllChar := by
  refine ⟨?_, ?_⟩
  · intro K _ r hr F hF j hprev
    exact froberg_lex_lower_bound_six_quartics hr F hF hprev
  · intro K _ r hbound
    exact hbound.elim (exists_quartic_witness_of_le_six K)
      (exists_quartic_witness_of_ge_126 K)

/-! ## Open questions -/

/-- **Fröberg's Conjecture for Six-Variable Quartics in Odd Positive Characteristic
(`char(K) = p ≥ 3`, `7 ≤ r ≤ 125`)**:
does every field `K` of odd prime characteristic `ringChar K ≥ 3` also admit, for each
`7 ≤ r ≤ 125`, an `r`-tuple of homogeneous quartics in `K[X_0, ..., X_5]` attaining
`frobergPredictedHilbert 6 4 r` in every degree `j : ℕ`? -/
@[open_question, search_keys "Froberg conjecture" "positive characteristic" "six variables" "quartics" "Hilbert function"]
def FrobergConjectureSixVariableQuarticsOddPositiveChar : Prop :=
  ∀ (K : Type) [Field K], 3 ≤ ringChar K →
    ∀ r : ℕ, 7 ≤ r → r ≤ 125 →
      ∃ F : Fin r → MvPolynomial (Fin 6) K,
        (∀ i, (F i).IsHomogeneous 4) ∧
        ∀ j : ℕ, quotientHilbertFunc F j = frobergPredictedHilbert 6 4 r j

/-- **Fröberg's Conjecture for Equal-Degree Quintics in Six Variables (`n = 6, d = 5`,
Characteristic Zero)**:
with `(n, d) = (6, 4)` settled in characteristic zero above, `(n, d) = (6, 5)` becomes the first
remaining open equal-degree slice of Fröberg's Conjecture in six variables. -/
@[open_question, search_keys "Froberg conjecture" "six variables" "quintics" "equal degree" "Hilbert series" "generic forms"]
def FrobergConjectureSixVariableQuinticsCharZero : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (r : ℕ),
    ∃ F : Fin r → MvPolynomial (Fin 6) K,
      (∀ i, (F i).IsHomogeneous 5) ∧
      ∀ j : ℕ, quotientHilbertFunc F j = frobergPredictedHilbert 6 5 r j

end TruthMines.FrobergSixVariableQuartics
