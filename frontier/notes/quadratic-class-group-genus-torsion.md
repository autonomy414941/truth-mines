# Frontier Note: `quadratic-class-group-genus-torsion`

## Context and Motivation

In Statement 34 (`ClassGroupsAndFields.lean`) of Levent Alpöge's 7 December 2026 41-statement release ([Hugging Face mirror](https://huggingface.co/datasets/nielsr/alpoge-lean-statements)), the Brumer–Silverman ideal class-group torsion conjecture (`Torsion2Param.ClassGroupTorsionWith`) asserts at degree $d = 2$ that for every torsion exponent $\ell \ge 1$ and every precision parameter $g \in \mathbb{N}$ ($\varepsilon = 1 / (g + 1)$),
$$\#\operatorname{Cl}(\mathcal{O}_K)[\ell] \;\le\; \mathrm{fiveExponentialsConstant}(3\ell, g) \cdot |\Delta_K|^{1/(g+1)}$$
across all quadratic number fields $K$ (`Module.finrank ℚ K = 2`).

This package (`TruthMines/QuadraticClassGroupGenusTorsion/`) formalizes **Gauss's exact genus theory of quadratic ideal class groups** and **Chevalley's exact ambiguous ideal class number formula** in pure-kernel Lean 4 (`0 sorry`, `0 native_decide`, standard three axioms) over Mathlib's `ClassGroup (𝓞 K)`, unconditionally settling the infinite family of all $2$-power torsion exponents $\ell = 2^k$ ($k \in \mathbb{N}$) and strictly reducing the quadratic Brumer–Silverman conjecture to odd prime exponents $p \ge 3$.

## Verified Results

1. **Quadratic Galois Involution, Prime Trichotomy, and $|{\mathcal{I}_K^\sigma} / {\mathcal{I}_{\mathbb{Q}}}| = 2^{\omega(|\Delta_K|)}$ (`QuadraticGaloisAndAmbiguousIdeals.lean`)**:
   - Constructs a canonical radical generator $z \in K$ with $z^2 = \Delta_K$, proving `IsGalois ℚ K`, explicit quadratic Hilbert's Theorem 90 (`quadratic_hilbert90`), odd-prime discriminant squarefreeness (`odd_prime_sq_not_dvd_discr`), and the local $p \equiv 3 \pmod 4$ obstruction to norm $-1$ (`no_norm_neg_one_of_prime_mod_four_eq_three`).
   - Proves the complete Dedekind prime trichotomy (ramified / inert / split) on `HeightOneSpectrum (𝓞 K)`, the conjugate-inverse law $\sigma_*(c) = c^{-1}$ on `ClassGroup (𝓞 K)`, and the exact ramified-parity isomorphism $\mathcal{I}_K^\sigma / \mathcal{I}_{\mathbb{Q}} \cong (\mathbb{Z}/2\mathbb{Z})^{\omega(|\Delta_K|)}$.

2. **Chevalley's Exact Ambiguous Class Formula and Dirichlet–Legendre Negative Pell Units (`ChevalleyAmbiguousAndUnitIndex.lean`)**:
   - Computes the exact unit cohomology index $|\mathcal{O}_K^{\times, +} / (\mathcal{O}_K^\times)^{1 - \sigma}| \in \{2, 4\}$ via `NumberField.sign_discr` and `NumberField.Units.exist_unique_eq_mul_prod` (Dirichlet's unit theorem), proving $|A_{\mathrm{amb}}(K)| = 2^{\omega(|\Delta_K|) - 1}$ when $\Delta_K < 0$ or an integral unit of norm $-1$ exists, and $|A_{\mathrm{amb}}(K)| = 2^{\omega(|\Delta_K|) - 2}$ (with $\omega(|\Delta_K|) \ge 2$) otherwise (`card_ambiguousClasses_exact`).
   - Deduces the Dirichlet–Legendre negative Pell unit theorem (`exists_unit_norm_neg_one_of_discr_pos_omega_eq_one`): every real quadratic field with $\omega(|\Delta_K|) = 1$ admits a unit $u \in (\mathcal{O}_K)^\times$ of norm $-1$.

3. **Gauss's Exact `2`-Torsion Formula, Odd Class Numbers, and Unconditional $2^k$-Torsion Bounds (`GaussGenusAndTwoPowerTorsion.lean`)**:
   - Proves `quadratic_classGroup_two_torsion_exact`:
     $$\#\operatorname{Cl}(\mathcal{O}_K)[2] = \begin{cases} 2^{\omega(|\Delta_K|) - 1} & \text{if } \Delta_K < 0 \;\lor\; \exists \alpha \in K,\; \operatorname{Algebra.norm}\mathbb{Q}\,\alpha = -1, \\ 2^{\omega(|\Delta_K|) - 2} & \text{otherwise,} \end{cases}$$
     constructing an explicit half-split $2$-torsion ideal class outside $A_{\mathrm{amb}}(K)$ when $\exists \alpha_0 \in K,\; \mathrm{N}(\alpha_0) = -1$ and $-1 \notin \mathrm{N}(\mathcal{O}_K^\times)$, and deducing the Gauss–Legendre odd class number characterization (`quadratic_odd_classNumber_iff`).
   - Proves `#Cl(𝓞_K)[2^k] ≤ 2^{k(\omega(|\Delta_K|) - 1)} ≤ fiveExponentialsConstant (3 * 2^k) g * |discr K|^{1/(g+1)}` (`quadratic_two_power_torsion_fiveExponentials`) and the exact equivalence reducing all $\ell \ge 1$ to odd primes $p \ge 3$ (`quadratic_brumer_silverman_iff_odd_primes`).

## Remaining Open Frontier

- **`QuadraticOddPrimeClassGroupTorsionConjecture` ($p \ge 3$ odd prime)**: The first open case is $p = 3$, which corresponds via Scholz's reflection theorem to Davenport–Heilbronn cubic number-field discriminant multiplicity ($d = 3$).
