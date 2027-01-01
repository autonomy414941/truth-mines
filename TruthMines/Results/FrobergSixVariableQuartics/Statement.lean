module

public import TruthMines.Core.Algebra.ArtinianMinorEngine.GradedDefinitions

/-!
# Statements for Fröberg's Conjecture on Six-Variable Quartics (`n = 6, d = 4`)

Defines the graded polynomial space `HomogSpace`, the degree-`j` homogeneous ideal subspace
`idealHomogSubmodule`, the graded quotient Hilbert function `quotientHilbertFunc`, and the
parameterized quartic-tuple map `quarticTupleOfCoeffs` on `QuarticMonomial`, together with the
two settled headline claims:

* `Claim.frobergConjectureSixVariableQuarticsCharZeroAndTwo`: universal nested `{0, 1}` quartic
  flag and principal Zariski-open loci `D(P_r)` (`r ≥ 7`) attaining `frobergPredictedHilbert 6 4 r`
  over every field `K` with `CharZero K ∨ ringChar K = 2`.
* `Claim.frobergLexicographicBoundAndBoundaryQuarticsAllChar`: arbitrary-characteristic Koszul
  second-syzygy Fröberg lexicographic lower bound for `r ≥ 7` and boundary attainment for
  `r ≤ 6` and `r ≥ 126`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.FrobergSixVariableQuartics

open TruthMines.Core.Algebra.ArtinianMinorEngine
open scoped BigOperators

noncomputable section

/-- The exponent enumeration in the fixed 6-variable coefficient space. -/
abbrev homogExponents6 (j : ℕ) := exps 6 j

theorem mem_homogExponents6 {j : ℕ} (e : Fin 6 →₀ ℕ) :
    e ∈ homogExponents6 j ↔ e.degree = j := mem_exps e

/-- The fixed-variable homogeneous polynomial space. -/
abbrev HomogSpace (K : Type*) [CommSemiring K] (j : ℕ) := Piece 6 K j

/-- Degree-`j` part of the generated ideal. -/
abbrev idealHomogSubmodule {K : Type*} [Field K] {r : ℕ}
    (F : Fin r → MvPolynomial (Fin 6) K) (j : ℕ) := part F j

/-- The graded quotient Hilbert function. -/
abbrev quotientHilbertFunc {K : Type*} [Field K] {r : ℕ}
    (F : Fin r → MvPolynomial (Fin 6) K) (j : ℕ) := hilbert F j

/-- Type of degree-`4` monomials in `6` variables (`Fintype` of cardinality `126`). -/
abbrev QuarticMonomial : Type := DegreeMonomial 6 4

/-- Irreducible degree-`4` exponent finset wrapper keeping `tupleSumFinset 6 4` opaque in `whnf`. -/
@[irreducible] def quarticExpFinset : Finset (Fin 6 →₀ ℕ) := homogExponents6 4

theorem mem_quarticExpFinset (d : Fin 6 →₀ ℕ) : d ∈ quarticExpFinset ↔ d.degree = 4 := by
  unfold quarticExpFinset
  exact mem_homogExponents6 d

/-- Homogeneous quartic `r`-tuple parameterized by `c : Fin r × QuarticMonomial → R`. -/
def quarticTupleOfCoeffs {R : Type*} [CommSemiring R] {r : ℕ}
    (c : Fin r × QuarticMonomial → R) : Fin r → MvPolynomial (Fin 6) R :=
  degreeTupleOfCoeffs quarticExpFinset mem_quarticExpFinset c

end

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
def Claim.frobergConjectureSixVariableQuarticsCharZeroAndTwo.{u} : Prop :=
  (∀ (K : Type u) [Field K], (CharZero K ∨ ringChar K = 2) →
    ∃ Φ : ℕ → MvPolynomial (Fin 6) K,
      (∀ k : ℕ, (Φ k).IsHomogeneous 4) ∧
      ∀ (r j : ℕ),
        quotientHilbertFunc (fun i : Fin r => Φ i.1) j =
          frobergPredictedHilbert 6 4 r j) ∧
  (∀ (K : Type u) [Field K], (CharZero K ∨ ringChar K = 2) →
    ∀ r : ℕ, 7 ≤ r →
      ∃ P : MvPolynomial (Fin r × QuarticMonomial) K,
        P ≠ 0 ∧
        ∀ c : Fin r × QuarticMonomial → K,
          MvPolynomial.eval c P ≠ 0 →
          ∀ j : ℕ,
            quotientHilbertFunc (quarticTupleOfCoeffs c) j =
              frobergPredictedHilbert 6 4 r j)

/-- **Characteristic-Free Fröberg Lexicographic Lower Bound and Boundary Attainment for
Six-Variable Quartics**:
over **every** field `K` of arbitrary characteristic `char(K) ≥ 0`:
1. For every `r ≥ 7`, every homogeneous quartic `r`-tuple `F` in `K[X_0, ..., X_5]` satisfies
   Fröberg's lexicographic lower bound: at the first degree `j` where `quotientHilbertFunc F` could
   deviate from `frobergPredictedHilbert 6 4 r`, `frobergPredictedHilbert 6 4 r j ≤ quotientHilbertFunc F j`.
2. For every `0 ≤ r ≤ 6` and every `r ≥ 126`, there exists a homogeneous quartic `r`-tuple in
   `K[X_0, ..., X_5]` attaining `frobergPredictedHilbert 6 4 r` in every degree `j : ℕ`. -/
def Claim.frobergLexicographicBoundAndBoundaryQuarticsAllChar.{u} : Prop :=
  (∀ (K : Type u) [Field K] (r : ℕ), 7 ≤ r →
    ∀ (F : Fin r → MvPolynomial (Fin 6) K), (∀ i, (F i).IsHomogeneous 4) →
      ∀ j : ℕ,
        (∀ m < j, quotientHilbertFunc F m = frobergPredictedHilbert 6 4 r m) →
        frobergPredictedHilbert 6 4 r j ≤ quotientHilbertFunc F j) ∧
  (∀ (K : Type u) [Field K] (r : ℕ), (r ≤ 6 ∨ 126 ≤ r) →
    ∃ F : Fin r → MvPolynomial (Fin 6) K,
      (∀ i, (F i).IsHomogeneous 4) ∧
      ∀ j : ℕ, quotientHilbertFunc F j = frobergPredictedHilbert 6 4 r j)

end TruthMines.Results.FrobergSixVariableQuartics
