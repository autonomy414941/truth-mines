# Exact `2`-Selmer Asymptotics, `(2π/3)` Rank-Shift Doubling, and Positive-Density Rank-`1` Bounds for `(π/3)`- and `(2π/3)`-Congruent Elliptic Curves

Lean 4 formalization of unconditional `2`-Selmer group asymptotics, exact `2`-adic sign-flip doubling, and rank-density theorems for the `(π/3)`- and `(2π/3)`-congruent number elliptic curve families over `ℚ`:

$$E_{n, \pi/3} : y^2 = x(x - n)(x + 3n), \qquad E_{n, 2\pi/3} : y^2 = x(x + n)(x - 3n) = E_{-n, \pi/3},$$

modeled directly on Mathlib's `WeierstrassCurve ℚ` (`pi3CongruentCurve ℚ (n : ℤ)` and `twoPi3CongruentCurve ℚ n`) and genuine global adelic `2`-Selmer groups (`Selmer2`, cut out by local Kummer images over `ℝ` and `ℚ_[ℓ]` for **every** prime `ℓ`).

## External Literature Context and Headline Advances

For `h ∈ {5, 13}`, let `S(X, h)` (`pi3SampleFinset h X`) denote the admissible family of squarefree integers `1 ≤ n ≤ X` with `n ≡ h (mod 24)` whose prime divisors all satisfy `p ≡ 1 (mod 4)`, and let `s(E) = dim_{𝔽₂} Sel^{(2)}(E/ℚ) - 2` (`selmerRankPi3 n`, `selmerRankTwoPi3 n`, so `# Sel^{(2)}(E/ℚ) = 4 · 2^{s(E)}`) denote the `2`-torsion-quotiented `2`-Selmer rank, following D. R. Heath-Brown (*Invent. Math.* 111, 1993, 171–195; *Acta Arith.* 72, 1995, 235–275), Kushal Bhowmick & Aprameyo Pal (`arXiv:2602.08912v2`, rev. July 28, 2026), and Kushal Bhowmick (*Proc. Math. Sci.* 136, Article 61, Dec 7, 2026).

1. **Refutation and Exact Replacement of Bhowmick & Pal (`arXiv:2602.08912v2`, Theorem 1.2, Remark 1.3, Lemmas 2.3, 2.7 & 4.3)**:
   Bhowmick & Pal (`arXiv:2602.08912v2`, Theorem 1.2) claimed that as `X → ∞`, the average of `2^{s(E_{n, π/3})}` over `S(X, h)` equals **`9`** (`36` for `# Sel^{(2)}(E_{n, π/3}/ℚ)`) for both `h = 5` and `h = 13`, and remarked in **Remark 1.3** on the unexplained discrepancy from Heath-Brown's classical average `3` across odd/even parity classes.
   We prove unconditionally (`abs_sum_two_pow_selmerRankPi3_sub_main_le`, `tendsto_avg_two_pow_selmerRankPi3`, `Pi3CongruentSelmerMomentReplacement` in `Questions.lean`) that **`9` is false on both residue classes**: the true asymptotic averages of `2^{s(E_{n, π/3})}` are **`4`** on `S(X, 5)` and **`5`** on `S(X, 13)` (`16` and `20` for `# Sel^{(2)}(E_{n, π/3}/ℚ)`), with quantitative sum error `O(X (log X)^{-5/8} (log log X)^4)` and sample growth `# S(X, h) ≥ c₀ X / √(log X)`.
   Two independent structural errors in `arXiv:2602.08912v2` account for the `4.5×` (`9` vs `4`) and `1.8×` (`9` vs `5`) discrepancies:
   - **Missing `2`-adic parity constraint**: Lemmas 2.3 and 2.7 of `arXiv:2602.08912v2` omit a `2`-adic local solubility condition (`2 ∣ X W` in homogeneous quartic coordinates; in our `ℚ_[2]` Kummer model `LocalKummerPlaces.lean` and `AdelicSelmerRankShift.lean`, `Sel^{(2)}(E_{n, π/3}/ℚ) ≃ ℤ/2ℤ × selmerPlusSubmodule`), inflating `# Sel^{(2)}(E_{n, π/3}/ℚ)` by an exact factor of `2`.
   - **Overlooked `24`-th maximal unlinked `4`-plane**: on `𝔽₂⁴` equipped with the hyperbolic linking form `linkBit((x₁, y₁, u₁, v₁), (x₂, y₂, u₂, v₂)) = (u₁ + u₂)(x₁ + x₂) + (v₁ + v₂)(y₁ + y₂)`, Lemma 4.3 of `arXiv:2602.08912v2` counted only `18` `3`-character-trivial contributions (`2 · 9 = 18`). In fact (`HyperbolicUnlinkedPlanes.lean`), `O⁺(4, 𝔽₂)` has exactly **`24`** maximal totally isotropic (`isUnlinkedSet`) `4`-planes, stratified by the number `c = threeCount U` of active `3`-character buckets (`threeExp(x, y, u, v) = x + y + x y = 1`):
     - `9` planes with `c = 0` (each contributing `+1`),
     - `8` planes with `c = 1` (each contributing `(1/2)^{ω_{5 mod 12}(n)} = o(1)`),
     - `6` planes with `c = 2` (each contributing `1_{ω_{5 mod 12}(n) = 0} = o(1)`),
     - `0` planes with `c = 3`, and
     - **`1` invariant plane `{6, 7, 14, 15}` with `c = 4`**, carrying the deterministic global product `∏_{p ∣ n} (3 / p) = (3 / n) = -1` on `S(X, 5)` and `+1` on `S(X, 13)`.
     Hence `2 · 2^{s(E_{n, π/3})} = (9 ∓ 1) + o(1) = 8 + o(1)` (`h = 5`) and `10 + o(1)` (`h = 13`), dividing by `2` to **`4`** and **`5`** and explaining the parity split noted in Remark 1.3.

2. **Exact `2`-Selmer Doubling and Asymptotic Moments `8` and `10` for `(2π/3)`-Congruent Curves (Advancing Bhowmick, *Proc. Math. Sci.* 136:61, Dec 2026)**:
   Comparing `E_{n, π/3}` (`+n`) and `E_{n, 2π/3} = E_{-n, π/3}` (`-n`) across every completion (`AdelicSelmerRankShift.lean`) shows that all odd-prime local conditions coincide, while flipping `+n ↦ -n` (`5 ↔ 3 mod 8`) at `ℚ_[2]` unlocks one additional independent `𝔽₂`-generator (`(-1, 1)`), proving `# Sel^{(2)}(E_{n, 2π/3}/ℚ) = 2 · # Sel^{(2)}(E_{n, π/3}/ℚ)` and `s(E_{n, 2π/3}) = s(E_{n, π/3}) + 1` for every `n ∈ S(∞, 5) ∪ S(∞, 13)`, and establishing true asymptotic averages **`8`** on `S(X, 5)` and **`10`** on `S(X, 13)` (`TwoPi3CongruentSelmerDoublingAndMoments` in `Questions.lean`).

3. **Unconditional Positive-Density Exact Rank-`1` Theorem on `S(X, 13)` and Upgraded Low-Rank / Mean-Rank Corollaries**:
   - **Exact `2`-Selmer parity (`even_selmerRankPi3_of_admissible_five`, `odd_selmerRankPi3_of_admissible_thirteen`)**: via the `𝔽₂` Laplacian-duality dimension parity theorem `dim_{𝔽₂} selmerPlusSubmodule ≡ 1 + ∑_i t_i (mod 2)` (`LaplacianParity.lean`), `s(E_{n, π/3})` is always even on `S(∞, 5)` and always odd (`≥ 1`, `# Sel^{(2)} ≥ 8`) on `S(∞, 13)`.
   - **Positive proportion of exact `2`-Selmer rank `1` on `S(X, 13)` (`density_selmerRankPi3_eq_one_on_thirteen`)**: because odd `s ≥ 3` forces `2^s - 2 ≥ 6`, our true average `5 < 8` implies that at least **`1 / 2 - O((log X)^{-1/8} (log log X)^4)`** of `n ∈ S(X, 13)` satisfy **`s(E_{n, π/3}) = 1`** (`# Sel^{(2)}(E_{n, π/3}/ℚ) = 8`, and `s(E_{n, 2π/3}) = 2`) — a positive-density rank-`1` theorem unattainable from Bhowmick & Pal's Corollary 6.8 (`9 > 8`).
   - **Low-rank density `≥ 4 / 5 - o(1)` on `S(X, 5)` (`density_selmerRankPi3_le_two_on_five`)**: improves Bhowmick & Pal Corollary 6.3 (`s ∈ {0, 2}`) from `7 / 16 = 0.4375` to **`4 / 5 = 0.8`**.
   - **Mean `2`-Selmer rank `≤ 2 + o(1)` (`mean_selmerRankPi3_le`)**: parity-secant bounds through `{0, 2}` and `{1, 3}` improve Bhowmick & Pal Corollaries 6.2 & 6.7 (`≤ log₂ 9 ≈ 3.17`) to **`≤ 2 + O((log X)^{-1/8} (log log X)^4)`** on both `S(X, 5)` and `S(X, 13)`.

## Module Architecture

| Module | Contents |
|---|---|
| `WeierstrassTwoDescent.lean` | `pi3CongruentCurve K m`, `twoPi3CongruentCurve K n`, nonsingularity (`IsElliptic`), complete `2`-torsion `{O, (0, 0), (m, 0), (-3m, 0)}`, Kummer homomorphism `pi3KummerHom`, `ker_pi3KummerHom_eq_double_range`, and local surjectivity helper. |
| `LaplacianParity.lean` | Symplectic/Laplacian `𝔽₂`-duality theorem (`selmerPlusSubmodule_finrank_parity_and_card`) proving `dim_{𝔽₂} V⁺ ≡ 1 + ∑ t_i (mod 2)` for symmetric zero-row-sum matrices over `𝔽₂`. |
| `LocalKummerPlaces.lean` | Base-change functoriality `pi3LocalMap_pi3KummerHom` and complete Hensel/square-class characterization of local Kummer images over `ℝ`, unramified `ℚ_[ℓ]`, ramified `ℚ_[p]` (`p ≡ 1 mod 4`), `ℚ_[3]`, and `ℚ_[2]` (`m ≡ 3, 5 mod 8`). |
| `AdelicSelmerRankShift.lean` | Genuine global adelic `2`-Selmer group `Selmer2`, additive equivalences `selmer2PosAddEquiv` (`ℤ/2ℤ × V⁺`) and `selmer2NegAddEquiv` (`ℤ/2ℤ × ℤ/2ℤ × V⁺`), exact doubling `# Sel^{(2)}(E_{n, 2π/3}) = 2 · # Sel^{(2)}(E_{n, π/3})`, and unconditional parity on `S(∞, 5)` and `S(∞, 13)`. |
| `HyperbolicUnlinkedPlanes.lean` | `16`-bucket character expansion of `# V⁺`, classification of all `24` maximal unlinked `4`-planes in `(𝔽₂⁴, linkBit)` stratified by `threeCount` (`9 + 8 + 6 + 0 + 1`), pointwise decomposition `two_mul_two_pow_selmerRankPi3_eq_main_plus_rem`, and small-support bound `abs_pi3SmallUnlinkedRem_le`. |
| `MultiplicativeSieveBounds.lean` | Dirichlet prime-reciprocal asymptotics modulo `q`, Wirsing–Chebyshev/Rankin upper bounds `O(X (log X)^{-5/8})` for `(3/4)^{ω(n)}` and `(1/2)^{ω_{5 mod 12}(n)}`, squarefree divisor bound `(1 + log M)^4`, and Wiener–Ikehara sample lower bound `card_pi3SampleFinset_lower_bound` (`≥ c₀ X / √(log X)`). |
| `QuadraticLindelof.lean` | Quadratic Dirichlet nonvanishing on `Re(s) > 1/2` via `QuadraticAlgebra ℚ (d : ℚ) 0` and `TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis`, Borel–Carathéodory + Hadamard three-lines `O(|d|^{1/64} (|t|+3)^{1/64})` bound in `5/8 ≤ Re(s) ≤ 2`, and smoothed Perron interval character bound `abs_sum_admissibleAll_jacobiSym_interval_le`. |
| `LinkedJacobiOscillation.lean` | `16`-tuple linked Jacobi sieve (`Case C` active-support grouping + `Case B` single-variable oscillation + `Case A` power-of-`2` sub-interval weighted Cauchy–Schwarz), proving `abs_sum_pi3LinkedRem_le`, exact `2`-Selmer moments `4`, `5`, `8`, `10`, and all rank-density corollaries. |
| `Questions.lean` | Consolidated statement/proof summary definitions (`Pi3CongruentAdelicTwoDescentModel`, `Pi3CongruentSelmerMomentReplacement`, `TwoPi3CongruentSelmerDoublingAndMoments`, `Pi3CongruentParityAndRankDensities`) and open BSD rank-`1` realization frontier (`Pi3CongruentMordellWeilRankOneDensityConjecture`). |
