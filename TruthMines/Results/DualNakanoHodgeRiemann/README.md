# Dual-Nakano Determinants and the Hodge–Riemann Cone on `ℂ⁴`

This package (`TruthMines.Results.DualNakanoHodgeRiemann`) resolves Question 6.2 of Zhangchi Chen ([`arXiv:2609.07964v2`](https://arxiv.org/abs/2609.07964), *Nakano-positive determinants outside the Hodge–Riemann cone*, September 2026, p. 16) in the negative and establishes full membership in the Dinh–Nguyên Hodge–Riemann cone ([*Illinois J. Math.* **57**(1) (2013), 121–144, Definition 2.1 and Problem 2.3](https://doi.org/10.1215/ijm/1403534489)) for `2 × 2` Hermitian matrices of constant `(1, 1)`-forms on `ℂ⁴` that are both Nakano positive and dual Nakano positive, without assuming simultaneous diagonalizability.

## Headline Claims and Mathematical Delta

| Claim in `Statement.lean` | Source Problem | Closest Prior Art | Result Specified Here |
| :--- | :--- | :--- | :--- |
| `Claim.question_6_2_negative` | Z. Chen, `arXiv:2609.07964v2` (2026), Question 6.2 (p. 16; see also Abstract, §1 p. 3, and §3 p. 9) | Chen Theorem A (`arXiv:2609.07964v2`, pp. 3, 8–9) constructed Nakano-positive (and, by transposition, dual Nakano-positive) `2 × 2` matrices on `ℂ⁴` with singular `L^{1, 1}_{det M}`, each failing the opposite positivity condition; Chen Theorem B proved invertibility under simultaneous diagonalizability (SD). | **Negative resolution**: no Hermitian `2 × 2` matrix `M` of constant `(1, 1)`-forms on `ℂ⁴` that is both Nakano positive and dual Nakano positive has singular Lefschetz map `L^{1, 1}_{det M}`. |
| `Claim.det_isHodgeRiemann_of_nakano_and_dualNakano` | T.-C. Dinh and V.-A. Nguyên, *Illinois J. Math.* **57** (2013), Problem 2.3; Z. Chen, `arXiv:2609.07964v2`, Problem 1.1, Theorem B, and Corollary 1.3 | Chen Corollary 1.3 (`arXiv:2609.07964v2`, p. 4) established Hodge–Riemann cone membership of `det M` on `ℂ⁴` (`k = 2`) only under the SD hypothesis `M = ∑_j B_j V_j`. | **Unconditional Hodge–Riemann cone membership**: for every Hermitian `2 × 2` matrix `M` of constant `(1, 1)`-forms on `ℂ⁴` that is both Nakano positive and dual Nakano positive and every positive definite `(1, 1)`-form `ω`, `det M` is Hodge–Riemann relative to `ω` across all bidegrees `p + q = 2`. |

## Proof Blueprint for `Solution.lean`

Every step below reduces to finite-dimensional complex/real linear algebra and exterior algebra over `Mathlib` and `TruthMines.Core.Geometry.Hodge`:

1. **Coordinate Basis & Unitary Invariance (`Coordinates.lean`)**:
   - Define the standard coordinate `1`-covectors `dz μ` and `dzBar ν` on `Fin 4 → ℂ` and the basic `(1, 1)`-forms `basic11 μ ν = (I / 2) • wedgeCovector (dz μ) (dzBar ν)` (`μ, ν : Fin 4`), together with `V_j = basic11 j j`.
   - Prove that `{basic11 μ ν | μ, ν : Fin 4}` is a `ℂ`-basis of `BidegreeForms 4 1 1` (`finrank ℂ = 16`), that `{dz_I ∧ dzBar_J | |I| = p, |J| = q}` is a `ℂ`-basis of `BidegreeForms 4 p q` (`finrank ℂ = Nat.choose 4 p * Nat.choose 4 q`), and that `formSesquilinear α (e_μ) (e_ν)` recovers the coefficient tensor `A_{(a, μ), (b, ν)}` of `M a b = ∑_{μ, ν} A_{(a, μ), (b, ν)} • basic11 μ ν`.
   - Verify that pullback along any complex linear automorphism `g ∈ GL_4(ℂ)` (in particular any unitary `U ∈ U(4)`) preserves `BidegreeForms 4 p q`, `IsRealForm`, `IsHermitian11Matrix 4 2`, `IsNakanoPositive 4 2`, `IsDualNakanoPositive 4 2`, `det2x2`, and bijectivity of `lefschetzMap 4 k p q`.

2. **Reduction of `ker L^{1, 1}_{det M}` to the `4 × 4` Off-Diagonal Matrix `H(M)` (`Coordinates.lean`)**:
   - Because `IsHermitian11Matrix 4 2 M` implies `det2x2 M ∈ BidegreeForms 4 2 2` and `IsRealForm (det2x2 M)`, `conjForm` commutes with `wedgeCovector · (det2x2 M)`. Hence if `ker (lefschetzMap 4 2 1 1 (det2x2 M) hΩ)` is nontrivial, taking `(γ + conjForm γ) / 2` or `(γ - conjForm γ) / (2 I)` yields a nonzero real `(1, 1)`-form `γ₀` with `wedgeCovector γ₀ (det2x2 M) = 0`.
   - By the spectral theorem for `4 × 4` Hermitian matrices (`Matrix.IsHermitian.spectral_theorem` in Mathlib), choose `U ∈ U(4)` diagonalizing `γ₀ = ∑_{p : Fin 4} (λ_p : ℂ) • V_p` with `λ : Fin 4 → ℝ`, `λ ≠ 0`.
   - Projecting `(∑_p λ_p V_p) ∧ det2x2 M = 0` onto the four diagonal `(3, 3)`-basis elements `∏_{q ≠ m} V_q` (`m : Fin 4`) gives `H(M) *ᵥ λ = 0`, where `H(M)_{i i} = 0` and, for `i ≠ j`, `H(M)_{i j} = c_{[4] \ {i, j}}` is the `V_r ∧ V_s` (`{r, s} = [4] \ {i, j}`) coefficient of `det2x2 M`:
     `c_{r s} = a_{r r} b_{s s} + a_{s s} b_{r r} - 2 Re(a_{r s} conj(b_{r s})) + ‖z_{r s}‖² + ‖z_{s r}‖² - 2 Re(z_{r r} conj(z_{s s}))`,
     with `a_{μ ν} = A_{(0, μ), (0, ν)}`, `b_{μ ν} = A_{(1, μ), (1, ν)}`, and `z_{μ ν} = A_{(0, μ), (1, ν)}`.

3. **Block Kronecker Positivity and Minkowski `ℝ^{1, 7}` Null-Cone Embedding (`MinkowskiNullCone.lean`)**:
   - Reindex `ℂ² ⊗ ℂ⁴ ≃ ⨁_{μ : Fin 4} ℂ²` so `A` has `2 × 2` blocks `P_{μ ν} = !![a_{μ ν}, z_{μ ν}; star z_{ν μ}, b_{μ ν}]` (`P.PosDef` from `IsNakanoPositive`) and `A^{PT}` has blocks `(P_{μ ν})ᵀ` (`(P^{PT}).PosDef` from `IsDualNakanoPositive`).
   - Conjugate `conj(P^{PT})` by the unitary block matrix `I₄ ⊗ !![0, 1; -1, 0]` to obtain `B_mix.PosDef` with `(i, j)`-block `ε P_{j i} ε⁻¹`, whose transpose is `P̂_{j i} = !![star b_{i j}, -z_{j i}; -star z_{i j}, star a_{i j}]`.
   - Restrict the positive definite `64 × 64` Kronecker product `P ⊗ₖ B_mix` (`Matrix.PosDef` of Kronecker product via positive definite square roots `P = Rᴴ R`, `B_mix = Sᴴ S`, `P ⊗ₖ B_mix = (R ⊗ₖ S)ᴴ (R ⊗ₖ S)`) along the injective `4`-column diagonal map `e_i ↦ ∑_{a : Fin 2} (e_a ⊗ f_i) ⊗ (e_a ⊗ f_i)` to prove that the `4 × 4` real symmetric matrix
     `(N_mix)_{i j} = 2 Re(a_{i j} conj(b_{i j})) - ‖z_{i j}‖² - ‖z_{j i}‖²`
     is strictly positive definite (`N_mix.PosDef`), with diagonal `(N_mix)_{i i} = 2 (a_{i i} b_{i i} - ‖z_{i i}‖²) > 0`.
   - Factor `(1 / 2) • N_mix = Y * Yᵀ` with invertible `Y : Matrix (Fin 4) (Fin 4) ℝ` (rows `y_i ∈ ℝ⁴` linearly independent, `‖y_i‖² = a_{i i} b_{i i} - ‖z_{i i}‖²`), and set `x_i = ![(a_{i i} + b_{i i}) / 2, (z_{i i}).re, (z_{i i}).im, (a_{i i} - b_{i i}) / 2] ∈ ℝ⁴` with Minkowski form `q_{1, 3}(x_i) = x_{i, 0}² - x_{i, 1}² - x_{i, 2}² - x_{i, 3}² = a_{i i} b_{i i} - ‖z_{i i}‖²`.
   - Then `X_i = (x_i, y_i) ∈ ℝ^{1, 7}` (`i : Fin 4`) are four linearly independent null vectors (`⟨X_i, X_i⟩_{1, 7} = 0`) satisfying `2 ⟨X_i, X_j⟩_{1, 7} = c_{i j}` for all `i ≠ j` (and in particular `c_{i j} > 0`).
   - In any Lorentzian inner product space of signature `(1, m)` (`m = 7`), the orthogonal complement `v^⊥` of a nonzero null vector `v` is negative semidefinite with radical `ℝ · v` (by Cauchy–Schwarz on the positive-definite `m`-dimensional spatial slice). Since `X₀, X₁, X₂, X₃` are linearly independent null vectors, `span{X₀, X₁, X₂, X₃}` has trivial radical; hence its Gram matrix `(⟨X_i, X_j⟩_{1, 7})` is nonsingular of signature `(1, 3)` (`det < 0`). Moreover, `H(M)_{i j} = c_{[4] \ {i, j}}` and the direct Gram-doubled matrix `C_{i j} = c_{i j}` (`i ≠ j`, `C_{i i} = 0`) have identical `4 × 4` determinant `det H(M) = det C = c₀₁² c₂₃² + c₀₂² c₁₃² + c₀₃² c₁₂² - 2 (c₀₁ c₂₃ c₀₂ c₁₃ + c₀₁ c₂₃ c₀₃ c₁₂ + c₀₂ c₁₃ c₀₃ c₁₂)` (verified directly by `ring` in Lean). Because `C = 2 Gram(X)` is nonsingular (`det C < 0`), `det H(M) = det C < 0`, forcing `λ = 0` and proving `Function.Bijective (lefschetzMap 4 2 1 1 (det2x2 M) hΩ)`.

4. **Pure Bidegrees and Deformation Path (`HodgeRiemannPath.lean`, `Solution.lean`)**:
   - Given any `IsPositive11Form 4 ω`, define the affine matrix path `M_t = (1 - t) • M + t • (ω • 1)` for `t ∈ [0, 1]`, and `Ωpath t = det2x2 (M_t)`.
   - Convexity of `IsNakanoPositive 4 2` and `IsDualNakanoPositive 4 2` (together with `ω • 1` being both Nakano and dual Nakano positive) implies `M_t` satisfies all hypotheses for every `t ∈ [0, 1]`, with `Ωpath 0 = det2x2 M` and `Ωpath 1 = formPow11 ω 2`.
   - Step 3 gives `IsLefschetzForm 4 2 1 1 (Ωpath t)` (`p = 1, q = 1, r = 0`).
   - Positivity `c_{i j}(M_t) > 0` in coordinates adapted to `ω = ∑_j V_j` gives `(Ωpath t) ∧ ω² = 2 (∑_{i < j} c_{i j}(M_t)) V₀ ∧ V₁ ∧ V₂ ∧ V₃ ≠ 0`, establishing `IsLefschetzForm 4 4 0 0 (wedgeRefEvenPow (Ωpath t) ω 1)` (`p = 1, q = 1, r = 1`).
   - For `(p, q) = (2, 0)` and `(0, 2)` (`r = 0`), in `6 × 6` two-form coordinates `dz_I ∧ dzBar_J` (`|I| = |J| = 2`), `lefschetzMap 4 2 2 0 (Ωpath t)` is represented up to permutation/signs by the `6 × 6` exterior restriction `(1 / 2) V_antiᴴ (P(M_t) ⊗ₖ (I₄ ⊗ ε) P(M_t) (I₄ ⊗ ε)ᴴ) V_anti`, which is strictly positive definite since `P(M_t).PosDef` and `V_anti` has linearly independent columns (`e_i ⊗ e_j - e_j ⊗ e_i` for `i < j`); conjugation gives `(0, 2)`.
   - Export `public theorem question_6_2_negative : Claim.question_6_2_negative` and `public theorem det_isHodgeRiemann_of_nakano_and_dualNakano : Claim.det_isHodgeRiemann_of_nakano_and_dualNakano` in `Solution.lean`.
