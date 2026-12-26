# Affirmative Resolution of Adamczewski–Bugeaud (2007) Power-Series Question 2 over Infinite Fields (`TruthMines.Results.PowerSeriesLittlewood`)

Pure-kernel Lean 4 formalization resolving **Question 2** of Boris Adamczewski and Yann Bugeaud,
*On the Littlewood conjecture in fields of power series*, in *Probability and Number Theory —
Kanazawa 2005*, Adv. Stud. Pure Math. **49**, Math. Soc. Japan, Tokyo, 2007, pp. 1–20
(`doi:10.2969/aspm/04910001`, `arXiv:math/0511680`, Section 2, eq. (2.2)), in the affirmative over
every **infinite** base field `k` of arbitrary characteristic (`0` or `p > 0`). (The finite-field
case of Question 2 remains open; for the real-number Question 2 from Adamczewski and Bugeaud's
separate paper *J. London Math. Soc.* (2) **73** (2006), 355–366, see
`TruthMines/Results/QuadraticLittlewood/`.)

## External Problem and Closest Prior Art

Let `k` be a field and `k((X⁻¹))` the field of formal Laurent series in `X⁻¹` equipped with the
degree valuation `|F| = 2^(deg F)` (realized here as `laurentNorm F = 2^(-F.order)` on
`LaurentSeries k = HahnSeries ℤ k`, where `X ↦ X⁻¹` embeds `k[X]` via `polyToLaurent` with
`|P| = 2^(P.natDegree)`) and polynomial distance `‖F‖ = |fracPart F| = inf_{P ∈ k[X]} |F - P|`
(`distToPoly`). A series `Θ ∈ k((X⁻¹))` lies in the set `Bad` (`IsBadlyApproxSeries`) if
`inf_{q ∈ k[X] \ {0}} |q| · ‖q Θ‖ > 0`, which is equivalent to `Θ` being irrational over `k(X)`
with continued-fraction partial quotients in `k[X]` of bounded degree.

When `k` is infinite, Davenport and Lewis (*Michigan Math. J.* **10** (1963), 157–160; see also
Baker, *Michigan Math. J.* **11** (1964), 247–250) proved that the unrestricted power-series
Littlewood conjecture (`inf_{q ∈ k[X] \ {0}} |q| · ‖q Θ‖ · ‖q Φ‖ = 0` for all `Θ, Φ`) is false.
When `k` is finite, Adamczewski and Bugeaud (2007, §1) noted that the unrestricted power-series
Littlewood conjecture was still unsolved (the related `t`-adic Littlewood conjecture was
subsequently disproved over `𝔽₃` by Adiceam, Nesharim, and Lunnon, *Duke Math. J.* **170** (2021),
2371–2419, `arXiv:1806.04478`).

In Section 2 of *On the Littlewood conjecture in fields of power series* (*Adv. Stud. Pure Math.*
**49** (2007), 1–20; `arXiv:math/0511680`), Adamczewski and Bugeaud first proved **Theorem 1**
(answering their **Question 1** over any field `k`): for every `Θ ∈ Bad` and every positive
non-increasing function `φ : ℤ_{≥ 1} → ℝ_{> 0}` with `φ(1) = 1` and `lim_{d → +∞} φ(d) = 0`, there
exists an effectively constructible uncountable subset `B_φ(Θ) ⊂ Bad` such that for every
`Φ ∈ B_φ(Θ)`, `1, Θ, Φ` are linearly independent over `k[X]` and
`|q|² · ‖q Θ‖ · ‖q Φ‖ ≤ 1 / φ(|q|)` holds for polynomials `q ∈ k[X]` of arbitrarily large degree.
Because every pair `(Θ, Φ) ∈ Bad²` satisfies a lower bound
`|q|² · ‖q Θ‖ · ‖q Φ‖ ≥ c(Θ, Φ) > 0` for all `q ≠ 0`, while `1 / φ(|q|) → +∞`, they asked
whether the diverging factor `1 / φ(|q|)` in Theorem 1 can be replaced by a finite constant:

> **Question 2** (Adamczewski–Bugeaud 2007, §2, eq. (2.2)). Given a power series `Θ ∈ Bad`, does
> there exist `Φ ∈ Bad` such that `1, Θ, Φ` are linearly independent over `k[X]` and
> $$\liminf_{\deg q \to +\infty} |q|^2 \, \|q \Theta\| \, \|q \Phi\| < +\infty \, ?$$

In the source paper, **Theorem 2** establishes the quadratic bound (2.2) only for the specific pair
`(Θ, Θ⁻¹)` under the assumption that the continued fraction expansion of `Θ` begins with infinitely
many palindromes, while **Theorems 3 and 4** relax the palindrome condition (`[U_k, V_k, …]` and
`[U_k, V^{[n_k]}, …]`) to obtain the ordinary Littlewood property (`inf |q| ‖q Θ‖ ‖q Φ‖ = 0`) for
`(Θ, Θ⁻¹)` and `(Θ, [V̄, V̄, …])`. For an arbitrary `Θ ∈ Bad(k((X⁻¹)))` without palindromic prefix
structure, Question 2 remained open.

## Main Machine-Checked Results and Novelty Breakdown

Over **every infinite field `k`** (of characteristic `0` or `p > 0`), we replace the diverging
`1 / φ(|q|)` upper bound of Adamczewski–Bugeaud Theorem 1 by the uniform constant `1 / 4` for
**every** `Θ ∈ Bad(k((X⁻¹)))`, resolving Question 2 in the affirmative over all infinite fields.
(Because our prefix-extension step uses Zariski non-vanishing of Padé determinants over an infinite
field, the finite-field case of Question 2 is not addressed here and remains open.)

- **Affirmative answer to Question 2 over infinite fields
  (`TruthMines.Results.PowerSeriesLittlewood.question2_powerSeries_affirmative`, `Solution.lean`; specification in `Statement.lean`, proof in `Question2Resolution.lean`)**:
  For every `[Field k] [Infinite k]` and every `Θ : LaurentSeries k` with `IsBadlyApproxSeries Θ`,
  there exists `Φ : LaurentSeries k` such that `IsBadlyApproxSeries Φ`,
  `ArePolyLinearlyIndependent Θ Φ`, `QuadraticLittlewoodSeriesBounded Θ Φ` (with constant `1 / 4`,
  hence `SatisfiesLittlewoodSeries Θ Φ`), and additionally `¬ ArePolyHomographic Θ Φ`.
- **Strengthening to `2^(ℵ₀)` pairwise `PGL₂(k(X))`-inequivalent witnesses
  (`TruthMines.Results.PowerSeriesLittlewood.question2_powerSeries_continuum_nonhomographic`,
  `Solution.lean`; specification in `Statement.lean`, proof in `Question2Resolution.lean`)**: Going beyond Question 2 itself, we prove the existence of a
  Cantor-indexed family `Φ : (ℕ → Bool) → LaurentSeries k` (constructed noncomputably via
  `Classical.choose` on non-empty Zariski-open Padé loci and classical case-splitting on collision
  with the `PGL₂(k(X))` orbit of `Θ`) such that every `Φ η` satisfies all Question 2 requirements
  with `Θ`, avoids the `PGL₂(k(X))` orbit of `Θ`, and satisfies `¬ ArePolyHomographic (Φ η₁) (Φ η₂)`
  whenever `η₁ ≠ η₂`, yielding `Cardinal.continuum` distinct homography classes in
  `Quotient (polyHomographySetoid k)`.
- **What builds on Blackburn (1998) vs. what is new in `PrefixPolynomialZaremba.lean`**:
  Simon R. Blackburn (*Orthogonal sequences of polynomials over arbitrary fields*, *J. Number
  Theory* **68** (1998), 99–111) characterized unconstrained rational functions `v / u` whose
  polynomial continued fraction has all partial quotients of degree `1` via non-vanishing of all
  Hankel/Padé determinants (`det_padeMat_ne_zero_iff_padeRegAt`, `euclid_linear_word_of_padeReg`).
  The new technical ingredient proved in `PrefixPolynomialZaremba.lean` is
  **`prefix_constrained_linear_quotients`**: given *any* prescribed non-empty positive-degree prefix
  word `U` and *any* target polynomial `f` with `deg f ≥ 4 · deg(wordDen U) + 2` over `[Infinite k]`,
  we parameterize the affine Bézout fiber `wordDen U · u + (polyWordMat U)₀₁ · v = f` and prove
  via explicit monomial-ray specializations (`padeRegAt_monomial_ray`) and `X`-padding witnesses
  (`padeRegAt_replicate_X`) that every Padé determinant along this fiber is a non-zero polynomial,
  yielding a non-zero scalar `c ∈ k` and a purely degree-`1` extension word `V` with
  `wordDen (U ++ V) = C c * f`.
- **Non-vacuity witness (`TruthMines.Results.PowerSeriesLittlewood.xi0_isBadlyApprox`,
  `HomographySeparation.lean`)**: Certifies on the proof spine that `xi0 k = [0; X, X, X, …]`
  satisfies `IsBadlyApproxSeries (xi0 k)` over every field `k`.

## Module Architecture

- `Foundations.lean`: Embedding `polyToLaurent : Polynomial k →+* LaurentSeries k`, ultrametric norm
  `laurentNorm`, polynomial fractional part `distToPoly`, Diophantine predicates
  (`IsBadlyApproxSeries`, `ArePolyLinearlyIndependent`, `QuadraticLittlewoodSeriesBounded`,
  `SatisfiesLittlewoodSeries`, `ArePolyHomographic`, `polyHomographySetoid`), continuant matrices
  `polyWordMat`, formal continued-fraction evaluation `evalPolyCF` with uniform Legendre lower bound
  `isBadlyApproxSeries_evalPolyCF`, and Gauss polynomial continued-fraction convergents
  `badlyApprox_gauss_convergents`.
- `PrefixPolynomialZaremba.lean`: Hankel/Sylvester Padé regularity matrices `padeMat`, multivariate
  Zariski non-vanishing over `[Infinite k]` along the affine Bézout fiber of an arbitrary prefix
  word `U`, and `prefix_constrained_linear_quotients`.
- `HomographySeparation.lean`: Characteristic-independent `PGL₂(k(X))` non-homography
  `not_arePolyHomographic_xi0_xi1` between `xi0 = [0; X, X, …]` and `xi1 = [0; X, X², …]` (valid
  including `char k = 2` via strong induction on `deg(A D - B C)`), four-conjugate polynomial norm
  factorization `four_conjugate_norm_poly`, and `homography_separation_of_periodic_blocks`.
- `Question2Resolution.lean`: Stage-synchronized recursive Zaremba construction (`stageTower`,
  `rawWitness`) alternating Cantor-encoded periodic homography-separation blocks, even stages
  aligning `wordDen` with `C c₁ * gaussDen Θ m₁` (`|Q|² · ‖Q Θ‖ · ‖Q Φ‖ ≤ 1 / 4`), and odd stages
  aligning `wordDen` with `C c₂ * X^(s+1) * gaussDen Θ m₂` (`k[X]`-linear independence), culminating
  in `question2_powerSeries_continuum_nonhomographic` and `question2_powerSeries_affirmative`.

## Package Layout

- [`Statement.lean`](Statement.lean): declares `laurentNorm`, `distToPoly`, `IsBadlyApproxSeries`, `ArePolyLinearlyIndependent`, `QuadraticLittlewoodSeriesBounded`, `SatisfiesLittlewoodSeries`, `ArePolyHomographic`, `polyHomographySetoid`, `Claim.question2_powerSeries_continuum_nonhomographic`, and `Claim.question2_powerSeries_affirmative`.
- [`Solution.lean`](Solution.lean): exports the proved public theorems `question2_powerSeries_continuum_nonhomographic` and `question2_powerSeries_affirmative`.
