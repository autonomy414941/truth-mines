# Fröberg's Conjecture for Six-Variable Quartics (`n = 6, d = 4`)

This package settles **Fröberg's Conjecture** (1985) for **equal-degree quartics in six variables
(`n = 6, d = 4`)** across **all** generator counts `r ≥ 0` over every field `K` of characteristic
`0` or `2` in pure-kernel Lean 4 (`0 sorry`, `0 native_decide`, standard axioms
`[propext, Classical.choice, Quot.sound]`).

## Prior Literature and Mathematical Scope

For `r` homogeneous forms `F_1, ..., F_r ∈ S = K[X_0, ..., X_{n-1}]` of equal degree `d`,
Fröberg conjectured that a Zariski-open dense set of `r`-tuples attains the minimal Hilbert series

$$H_{S / (F_1, \dots, F_r)}(t) \;=\; \left[\frac{(1 - t^d)^r}{(1 - t)^n}\right]_+,$$

where `[∑ c_j t^j]_+` truncates at the first non-positive coefficient. Prior equal-degree progress:

- **R. Fröberg (1985)**, [*Math. Scand.* **56**, 117–144](https://doi.org/10.7146/math.scand.a-12092):
  conjectured the formula, proved the lexicographic lower bound in low syzygy degrees, and settled
  `n ≤ 2` (and `n = 3` via **D. Anick (1986)**,
  [*Duke Math. J.* **53**(1), 165–189](https://doi.org/10.1215/S0012-7094-86-05311-1)).
- **R. P. Stanley (1980)**,
  [*SIAM J. Algebraic Discrete Methods* **1**(2), 168–184](https://doi.org/10.1137/0601021):
  settled `r = n + 1` in characteristic `0` via the Strong Lefschetz Property of monomial complete
  intersections (`(X_0^d, ..., X_{n-1}^d, (X_0 + ⋯ + X_{n-1})^d)`), which fails in characteristic `2`
  at `d = 4` because `(∑ X_i)^4 = ∑ X_i^4 ∈ (X_0^4, ..., X_5^4)`.
- **R. Fröberg and J. Hollman (1994)**,
  [*J. Symbolic Comput.* **17**(2), 149–157](https://doi.org/10.1006/jsco.1994.1008): settled
  equal-degree quadrics `d = 2` for `n ≤ 11` and cubics `d = 3` for `n ≤ 8`.
- **L. Nicklasson (2017)**,
  [*Comm. Algebra* **45**(8), 3390–3395](https://doi.org/10.1080/00927872.2016.1236932)
  ([`arXiv:1502.06762`](https://arxiv.org/abs/1502.06762)): settled the top `n` counts
  `C(n+d-1, d) - n < r ≤ C(n+d-1, d)` in general (covering `121 ≤ r ≤ 126` at `(6, 4)`) and
  settled equal-degree quartics up to `n = 5` (`(n, d) = (5, 4)`, Corollary 2).
- **M. Boij, E. Dannetun, and S. Lundqvist (2026)**,
  [`arXiv:2605.03872`](https://arxiv.org/abs/2605.03872): settled equal-degree `d > 2` up to
  degree `d + 2`.

Thus `(n, d) = (6, 4)` was the **first open equal-degree slice in six variables** and the **first
open equal-degree quartic slice** (`8 ≤ r ≤ 120` in characteristic `0`, and `7 ≤ r ≤ 125` in
characteristic `2`).

## Main Theorems Formalized

1. **Universal Nested `{0, 1}` Flag & Principal Zariski-Open Resolution in Characteristic `0` and `2`**
   (`universalQuarticFlag6Vars_quotientHilbertFunc`, `exists_six_variable_quartic_froberg_witness`,
   `froberg_conjecture_six_variable_quartics_zariski_open`,
   `Claim.frobergConjectureSixVariableQuarticsCharZeroAndTwo`):
   Over every field `K` with `CharZero K ∨ ringChar K = 2`, there exists a **single** explicit
   sequence `universalQuarticFlag6Vars K : ℕ → MvPolynomial (Fin 6) K` of `{0, 1}` quartics
   (`X_0^4, ..., X_5^4` followed by 120 sparse `{0, 1}` quartics in `A_4`) such that **every**
   `r`-prefix `(Φ 0, ..., Φ (r - 1))` (`r : ℕ`) attains `frobergPredictedHilbert 6 4 r` in every
   degree `j : ℕ`. Furthermore, for every `r ≥ 7`, Schur-complement minor extraction constructs a
   nonzero polynomial `P_r ∈ MvPolynomial (Fin r × QuarticMonomial) K` (`P_r ≠ 0`) on the
   `126r`-dimensional coefficient space whose principal Zariski-open locus `P_r(c) ≠ 0` attains
   Fröberg's predicted Hilbert function in all degrees.
2. **Unconditional Arbitrary-Characteristic Koszul Second-Syzygy Lexicographic Lower Bound &
   Boundary Attainment** (`froberg_lex_lower_bound_six_quartics`,
   `exists_quartic_witness_of_le_6`, `exists_quartic_witness_of_ge_126`,
   `Claim.frobergLexicographicBoundAndBoundaryQuarticsAllChar`):
   Because `H^{Fr}_{6, 4, 7}` already vanishes at degree `11 < 12 = 3 · 4`, no third Koszul
   syzygies occur before truncation for any `r ≥ 7`. Triangular injectivity of the two-step Koszul
   differential `koszulSecondMap` proves `frobergPredictedHilbert 6 4 r j ≤ quotientHilbertFunc F j`
   at the first potential deviation degree `j` over **every** field `K` of arbitrary characteristic
   `char(K) ≥ 0`.

## Module Architecture

| Module | Contents |
|---|---|
| [Core/Algebra/ArtinianMinorEngine.lean](../../Core/Algebra/ArtinianMinorEngine.lean) | Shared `BTree`, Fröberg coefficients, exponent enumeration, Koszul pairs, rank and determinant lemmas. |
| `GradedPolynomialHilbert.lean` | Six-variable graded subspaces, Macaulay maps, injectivity/surjectivity propagation, and arbitrary-characteristic two-step Koszul lexicographic lower bound (`r ≥ 7`). |
| `MinorCertChecker.lean` | `Mon6`, 24-bit base-16 packed monomial keys `packMon6`, `RowBST`, `ColTree`, `verifyMinorCert`, and the universal 120-form sparse `{0, 1}` quartic sequence `quarticWitnessForms6Vars` (`quarticWitnessForms6Vars_valid`). |
| `Quartic7And8Certificates.lean` | 7 pure-kernel `decide`-verified `GF(2)` left-inverse certificates for `r ∈ {7, 8}` (`s ∈ {1, 2}`, degrees `8..11`, up to `546 × 546`). |
| `Quartic9To14Certificates.lean` | 5 pure-kernel `decide`-verified `GF(2)` left-inverse certificates for `9 ≤ r ≤ 14` (`s ∈ [3..8]`, up to `580 × 580`, including `(8, 7, 448)` downward-propagated to `1 ≤ s ≤ 8, 4 ≤ j ≤ 7`). |
| `HighCountQuarticCertificates.lean` | 7 pure-kernel `decide`-verified `GF(2)` left-inverse certificates covering `15 ≤ r ≤ 125` across the remaining Koszul-free endpoint blocks plus `(120, 4, 120)` completing the universal nested flag at `r ≥ 126`. |
| `ArtinianMinorEngine.lean` | Complete-intersection (`r ≤ 6`) and full-span (`r ≥ 126`) attainment in all characteristics, `ZMod 2 → ℤ → K` odd-determinant lifting soundness of `verifyMinorCert`, and Schur-complement principal-Zariski-openness (`zariski_open_froberg_of_witness`). |
| `SixVariableQuarticTheorem.lean` | Interval-block propagation, `universalQuarticFlag6Vars` prefix attainment for all `r : ℕ`, and Zariski-open main theorems. |
| `Statement.lean` | Public definitions (`homogSubmodule`, `quotientHilbertFunc`, `frobergPredictedHilbert`, `QuarticMonomial`, `quarticOfCoeffs`, `attainsFrobergHilbert`) and settled `Claim.*` propositions. |
| `Solution.lean` | Exports machine-checked proofs for every `Claim.*` declaration in `Statement.lean`. |
