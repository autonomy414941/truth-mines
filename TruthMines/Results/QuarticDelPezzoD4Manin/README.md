# Manin–Peyre Conjecture for the Non-Split `D₄` Quartic Del Pezzo Family `S_d` (`∀ d : ℤ, ¬ IsSquare d`)

## Overview

For any non-square integer `d ∈ ℤ` (`¬ IsSquare d`), let `S_d ⊂ ℙ⁴_ℚ` be the quartic del Pezzo
surface given by the complete intersection of two quadrics

`Q₁(x) = x₀ x₁ - x₂² = 0`,
`Q_{2,d}(x) = x₁ x₄ - (x₃² - d x₀²) = 0`.

This package formalizes and proves in pure Lean 4 (`0 sorry`, standard 3 axioms only) the
**Manin–Peyre Conjecture**—including strict positivity of Peyre's adelic Tamagawa leading constant
`c_Peyre(S_d) > 0` and an explicit full-log-saving error term `O_d(B (log B)²)`—for the
**parameterized non-split `D₄` (Lipman `C₃`) quartic del Pezzo family `S_d`** across every
non-square integer `d ∈ ℤ`
(covering both imaginary quadratic splitting fields `ℚ(√d)`, `d < 0`, of arbitrary class number and
real quadratic splitting fields `ℚ(√d)`, `d > 1`, with indefinite binary norm `x₃² - d x₀²` and
unbounded real hyperbolic cusps `t₃ = ±√d t₂²`), counting `ℚ`-rational points on the open
complement `U_d = S_d \ (ℓ_+ ∪ ℓ_-)` of the two geometric `(-1)`-lines with respect to the
anticanonical `ℓ_∞` projective Weil height `H_{-K_{S_d}}(P) = max_{0 ≤ i ≤ 4} |x_i|`
(`-K_{S_d} = 𝒪_{S_d}(1)`):

* `TruthMines.Results.QuarticDelPezzoD4Manin.peyreConstant_pos` (`0 sorry` in `Solution.lean`, specified as `Claim.peyreConstant_pos` in `Statement.lean`, proved via `Asymptotic.lean`):
  `∀ {d : ℤ}, ¬ IsSquare d → 0 < peyreConstant d`
* `TruthMines.Results.QuarticDelPezzoD4Manin.manin_peyre_error` (`0 sorry` in `Solution.lean`, specified as `Claim.manin_peyre_error` in `Statement.lean`, proved via `Asymptotic.lean`):
  `∀ {d : ℤ}, ¬ IsSquare d → ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 2 ≤ B → |((rationalPointsBoundedHeight d B).ncard : ℝ) - peyreConstant d * B * (Real.log B) ^ 3| ≤ C * B * (Real.log B) ^ 2`
* `TruthMines.Results.QuarticDelPezzoD4Manin.manin_peyre_asymptotic` (`0 sorry` in `Solution.lean`, specified as `Claim.manin_peyre_asymptotic` in `Statement.lean`, proved via `Asymptotic.lean`):
  `∀ {d : ℤ}, ¬ IsSquare d → Tendsto (fun B : ℝ => ((rationalPointsBoundedHeight d B).ncard : ℝ) / (B * (Real.log B) ^ 3)) atTop (𝓝 (peyreConstant d))`

## Geometric Model, Invariants, and Leading Constant

Directly from local affine charts of `ℙ⁴_ℚ` for any non-square integer `d` (`¬ IsSquare d`, hence
`d ≠ 0`; over `ℚ̄` every `d ≠ 0` has geometric singularity type `D₄`, whereas rational squares
`d ≠ 0` yield the split `D₄` surface of Picard rank `6` treated by Derenthal and Tschinkel, 2007):

* **Unique `D₄` (arithmetic Lipman `C₃`) singularity at `ξ = [0 : 0 : 0 : 0 : 1]`**:
  The Jacobian minor `∂(Q₁, Q_{2,d}) / ∂(x₀, x₄) = x₁²` is nonzero whenever `x₁ ≠ 0`, and on
  `S_d ∩ {x₁ = 0}` (`x₂ = 0`, `x₃² - d x₀² = 0`) the minor `∂(Q₁, Q_{2,d}) / ∂(x₁, x₃) = -2 x₀ x₃`
  vanishes only at `x₀ = x₃ = 0`. On `x₄ = 1`, eliminating `x₁ = x₃² - d x₀²` gives
  `x₂² = x₀ (x₃² - d x₀²)`: a du Val `D₄` singularity over `ℚ̄` and an arithmetic Lipman `C₃`
  rational double point over `ℚ` (J. Lipman, *Publ. Math. IHÉS* **36** (1969), §24). By U. Derenthal
  and D. Loughran (*J. Math. Sci.* **171** (2010), 714–724, `arXiv:0910.2717`; cf. U. Derenthal,
  *Math. Z.* **264** (2010), 789–802), `S_d` is neither toric nor an equivariant compactification
  of `𝔾_a²`. Over `ℚ̄` it is uniquely an equivariant compactification of the weight-`2` semidirect
  product `G₂ = 𝔾_a ⋊_{φ₂} 𝔾_m` (`φ₂(t)(b) = t² b`, acting on `x₁ = 1` via
  `(b, t) · (t₂, t₃) = (t t₂, t² t₃ + b)`; U. Derenthal and D. Loughran, *Proc. Edinb. Math. Soc.*
  **58** (2015), 149–168, `arXiv:1212.3518`, Theorem 1 and Lemma 15).
* **Anticanonical height and open complement `U_d`**: By adjunction on `S_d = V(Q₁, Q_{2,d}) ⊂ ℙ⁴_ℚ`,
  `-K_{S_d} = 𝒪_{ℙ⁴}(5 - 2 - 2)|_{S_d} = 𝒪_{S_d}(1)` (`(-K_{S_d})² = 4`). The two geometric lines
  `ℓ_± = {x₁ = x₂ = x₃ ∓ √d x₀ = 0}` have scheme-theoretic union `{x₁ = x₂ = x₃² - d x₀² = 0}`
  over `ℚ` (`OffLines`). On `S_d`, `OffLines` is equivalent to `x₁ ≠ 0`
  (`onSurfaceCoord_and_offLinesCoord_iff`), and for `¬ IsSquare d` we have `(ℓ_+ ∪ ℓ_-)(ℚ) = {ξ}`,
  so `U_d(ℚ) = S_d^{\mathrm{sm}}(ℚ) = S_d(ℚ) \ {ξ}`.
* **Crepant minimal resolution `π : S̃_d → S_d` and Peyre's constant (`peyreConstant`)**:
  On the minimal desingularization `S̃_d`, `Pic(S̃_{d,ℚ̄}) = ⨁_{i=1}^4 ℤ E_i ⊕ ℤ L_+ ⊕ ℤ L_-` with
  `π*(-K_{S_d}) = -K_{S̃_d} = 4 E₁ + 2 E₂ + 3 (E₃ + E₄) + 2 (L_+ + L_-)`. For `¬ IsSquare d`,
  `Gal(ℚ(√d)/ℚ)` fixes `E₁, E₂` and swaps `E₃ ↔ E₄` and `L_+ ↔ L_-`, giving `Pic(S̃_d) ≅ ℤ⁴`
  (`ρ(S̃_d) = 4`, exponent `ρ(S̃_d) - 1 = 3`), `β(S̃_d) = |H¹(ℚ, Pic(S̃_{d,ℚ̄}))| = 1`,
  `α(S̃_d) = 1 / 288` (`alphaPeyre`; R. de la Bretèche and T. D. Browning,
  *Math. Proc. Camb. Phil. Soc.* **143** (2007), 579–605, `arXiv:math/0502510`, §2, eq. (2.4) and
  §5.1), and
  `L(s, Pic(S̃_{d,ℚ̄})) = ζ(s)⁴ L(s, χ_{D_K})²` where `D_K` (`fundamentalDisc d`) is the fundamental
  discriminant of `K = ℚ(√d)`. Evaluating the real and `p`-adic Leray Tamagawa integrals on the
  open dense full-measure affine chart `x₁ = 1` (`det ∂(Q₁, Q_{2,d}) / ∂(x₀, x₄) = 1`) yields
  `ω_∞(S̃_d) = ∫_{ℝ²} max(1, t₂², |t₃|, |t₃² - d t₂⁴|)⁻¹ dt₂ dt₃` (`omegaInfty d`),
  `ω_p(S̃_d) = 1 + 2 / p + 1 / p² + ((p - 1) / p) ∑_{m ≥ 1} N_d(p^m) / p^{⌈m / 2⌉}` (`omegaAdic d p`;
  equal to `1 + (4 + 2 χ_{D_K}(p)) / p + 1 / p²` for every odd prime `p ∤ 2 d`, while capturing
  non-squarefree prime factors `p ∣ squarePart d` such as `d = 18, p = 3` where `ω₃ = 8 / 3`, and
  `5 / 2` at `d = -1, p = 2`), and
  `c_Peyre(S_d) = (1 / 288) · ω_∞(S̃_d) · L(1, χ_{D_K})² · ∏_p (1 - p⁻¹)⁴ (1 - χ_{D_K}(p) p⁻¹)² ω_p(S̃_d)`.
* **Formal scope vs. geometric exposition**: `Model.lean` defines `P4`, `OnSurface`, `OffLines`,
  `anticanonicalHeight`, `rationalPointsBoundedHeight`, `fundamentalDisc`, `quadChar`,
  `dirichletLOne`, `omegaInfty`, `omegaAdic`, `eulerProductAdic`, and `peyreConstant` from first
  principles (`0 sorry`). Because `manin_peyre_asymptotic` is kernel-checked with `peyreConstant d`
  as its limit, `peyreConstant d` is certified in Lean as the unique true leading constant for
  `S_d`; the scheme-theoretic blow-up resolution `π : S̃_d → S_d` and its identification of
  `ρ(S̃_d) = 4`, `α(S̃_d) = 1 / 288`, `β(S̃_d) = 1` with Peyre's abstract formula are mathematical
  exposition matching `QuinticDelPezzoManin` and `DegreeTwoIndexTwoManin`.

## Prior Literature and Novelty

1. **Published `D₄` results (`d = -1` and split `d = 1`) vs. arbitrary quadratic splitting fields**:
   For the single Gaussian surface `d = -1` (`ℚ(i)`), R. de la Bretèche and T. D. Browning
   (*Math. Proc. Camb. Phil. Soc.* **143** (2007), 579–605, `arXiv:math/0502510`, Theorem 2 and §3)
   constructed an elementary integral sub-torsor descent and proved the full polynomial expansion
   `N_{U_{-1}, H}(B) = B P(log B) + O_δ(B^{1 - δ})` for every `0 < δ < 3 / 32` (which already
   yields the leading-monomial error `O(B (log B)²)` at `d = -1`). The split `D₄` surface (`d = 1`,
   `ρ = 6`, `c B (log B)⁵`) was proved by U. Derenthal and Y. Tschinkel (2007). Extending the
   non-split `D₄` Manin–Peyre asymptotic from `d = -1` to **all non-square integers `d ∈ ℤ`**
   requires three genuinely new ingredients absent at `d = -1`:
   * **Square-part stratification (`squarePart d > 1`)**: `Torsor.lean` stratifies the sub-torsor
     by `g ∣ squarePart d` and `Coprime w₁ (squarePart d / g)` and evaluates the resulting
     multi-shell `p`-adic Euler factors at primes `p ∣ squarePart d` (including primes `p ∤ 2 D_K`
     such as `d = 18, p = 3`).
   * **Unbounded real hyperbolic cusps (`d > 1`)**: Whereas `x₃² + x₀²` (`d = -1`) has compact
     archimedean fibers, positive non-square `d > 1` produces indefinite fibers `|t₃² - d t₂⁴| ≤ R`
     along the unbounded cusps `t₃ = ±√d t₂²`, handled uniformly via decoupled two-interval
     congruence sieving in `y₃`, direct Lebesgue integrability of `M_d(t₂, t₃)^{-7/8}` on `ℝ²`
     (`integrable_archHeightDenom_rpow_neg_seven_eighths`), whole-space integrability of the
     logarithmic moments `M_d(t₂, t₃)⁻¹ (log M_d(t₂, t₃))^k` (`0 ≤ k ≤ 3`), finite measure of
     `{M_d(t₂, t₃) ≤ B}`, and the `O_d(B^{-1/8})` exterior integral tail bound for the unweighted
     reciprocal `∫_{M_d(t₂, t₃) > B} M_d(t₂, t₃)⁻¹ dt₂ dt₃`.
   * **Arbitrary quadratic discriminants `D_K`**: Handled unconditionally for all `¬ IsSquare d` via
     `L(1, χ_{D_K}) ≠ 0` and `6`-fold real Dirichlet hyperbola convolution without class-number-one
     or unit-group restrictions.
2. **Comparison with split-torsor and harmonic-analysis methods on other families**:
   * U. Derenthal and M. Pieropan (*Trans. Amer. Math. Soc.* **373** (2020), 8485–8524,
     `arXiv:1907.09431`, §§1.3–1.4, Theorem 1.1) introduced the split-torsor / o-minimal method and
     proved Manin's conjecture for all non-split **`A₃ + A₁`** quartic del Pezzo surfaces over
     arbitrary number fields (covering both positive and negative non-square parameters), which is
     a distinct singularity type from the non-split `D₄` family `S_d` treated here.
   * Although `S_d` is geometrically an equivariant compactification of the weight-`2` semidirect
     product `G₂ = 𝔾_a ⋊_{φ₂} 𝔾_m` (`arXiv:1212.3518`, Lemma 15), the height-zeta method of
     S. Tanimoto and Y. Tschinkel (*Contemp. Math.* **566** (2012), 119–157, `arXiv:1104.0266`,
     §5) treats equivariant compactifications whose boundary components are geometrically
     irreducible (split) over the ground field; for `¬ IsSquare d`, the `Gal(ℚ(√d)/ℚ)`-conjugate
     non-split boundary of `S̃_d` places `S_d` outside `[TT12]`.

## Module Architecture (`TruthMines/Results/QuarticDelPezzoD4Manin/`)

* `Model.lean` (`0 sorry`): Exact `ℚˣ`-orbit projective space `P4`, `OnSurface`, `OffLines`,
  `onSurfaceCoord_and_offLinesCoord_iff`, `anticanonicalHeight`, `fundamentalDisc`, `quadChar`,
  `dirichletLOne`, `omegaInfty`, `omegaAdic`, `eulerProductAdic`, and `peyreConstant`.
* `Torsor.lean` (`0 sorry`): Plane-conic `C₀ = {x₀ = x₂ = 0, x₁ x₄ = x₃²}` `O(B)` bound and
  exact `1`-to-`1` bijection between `(U_d \ C₀)(ℚ)` and rational `ℤ`-gcd sub-torsor tuples
  `(g | s_d, w₁, v₂, y₁, y₂, y₀, y₃, ε₂)` across all `¬ IsSquare d`.
* `LocalDensities.lean` (`0 sorry`): Real cusp integrability `M_d^{-7/8} ∈ L¹(ℝ²)` (`d ≠ 0`),
  whole-space integrability of `M_d⁻¹ (log M_d)^k` (`0 ≤ k ≤ 3`), unweighted `O_d(B^{-1/8})`
  exterior tail bound `∫_{M_d > B} M_d⁻¹ ≤ C B^{-1/8}`, and strict positivity `0 < omegaInfty d`
  (for both `d < 0` and `d > 1`), `DirichletCharacter` identification and nonvanishing
  `0 < dirichletLOne d` with quantitative `O(|D_K| / N)` Abel tail bound, `p`-adic Euler product
  convergence and positivity `0 < eulerProductAdic d`, and `peyreConstant_pos_impl`.
* `FiberSieve.lean` (`0 sorry`): Decoupled `y₃` two-interval congruence sieve across both compact
  (`d < 0`) and unbounded real hyperbolic cusp (`d > 1`) domains and Möbius–Fubini `y₀` coprime
  interval sieve (each aggregating to `O_d(B (1 + log B))`, hence `O_d(B log B)` for `B ≥ 2`),
  together with Chinese Remainder multiplicative factorization of `torsorCoeff d n`.
* `HyperbolaSieve.lean` (`0 sorry`): Exact prime-power generating-series telescope
  `∑' k, torsorCoeff d (p ^ k) = omegaAdic d p` across all primes (including `p = 2` and
  `p ∣ squarePart d`), Dirichlet cofactor `afH d = afA d * afMInv d` (convolving `afA d` with the
  local degree-`16` inverse factor `afMInv d` for `ζ(s)⁴ L(s, χ_{D_K})²` under weights
  `(w₁⁴, y₂², g² y₁², v₂³)`), and local factor identity
  `∑' k, afH d (p ^ k) / p ^ k = localEulerFactor d p`.
* `AdicEulerProduct.lean` (`0 sorry`): Good-prime cancellation `afH d p = 0` and normalized
  `σ = 19 / 20`-weighted bounds `|afH d (p ^ k)| / (p ^ k)^{19/20} = O(p^{-6/5})` (`1 ≤ k ≤ 4`) for
  odd primes `p ∤ 2 d` (`|afH d (p²)| ≤ 3`, `|afH d (p³)| ≤ 4 p`, `|afH d (p⁴)| ≤ 21 p²`), uniform
  polynomial-geometric bounds across all prime powers, `σ = 19 / 20` absolute convergence
  `∑' m, |afH d m| / m^{19/20} < ∞`, and global Euler product identification
  `∑' m, afH d m / m = eulerProductAdic d`.
* `ConvolutionAsymptotic.lean` (`0 sorry`): Quantitative Dirichlet hyperbola bound for
  `1 * χ_{D_K}`, uniform `O_d(1)` log-moment evaluations (`r = 0, 1, 2`), `5`-step sequential
  convolution summation to `sum_afA_approx`, finite-volume indicator integration over
  `{t ∈ ℝ² : archHeightDenom d t ≤ B}`, real-cusp completion combining whole-space log-moment
  integrability with the unweighted `O_d(B^{-1/8})` exterior reciprocal tail bound, and
  `manin_peyre_error_impl`.
* `Asymptotic.lean` (`0 sorry`): Headline theorems `peyreConstant_pos`, `manin_peyre_error`, and
  `manin_peyre_asymptotic`.
* `Statement.lean` / `Solution.lean` (`0 sorry`): Public `Claim.peyreConstant_pos`,
  `Claim.manin_peyre_error`, and `Claim.manin_peyre_asymptotic` specifications and kernel-checked
  proofs.
