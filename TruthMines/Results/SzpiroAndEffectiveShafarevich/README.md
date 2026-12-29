# Class-Number-Free Polynomial Szpiro and Effective Shafarevich Bounds for Elliptic Curves

Pure-kernel Lean 4 formalization (`0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only) proving an unconditional, modularity-free, class-number-free polynomial Szpiro and Effective Shafarevich bound for general elliptic curves over bounded-degree algebraic number fields (`general_elliptic_polynomial_szpiro_and_effective_shafarevich`).

## Main Result

Operating directly on Mathlib's native `WeierstrassCurve K` (`[W.IsElliptic]`) via its local valuation DVR minimal models `W.minimal (localRingAtPlace v)`, for every degree bound $d_{\max} \in \mathbb{N}$ and every $\varepsilon > 0$ there exists an explicit constant $C(d_{\max}, \varepsilon) > 0$ (independent of the class number $h_K$, unit regulator $R_K$, and cardinality $|S|$) such that for every algebraic number field $K$ with $[K : \mathbb{Q}] \le d_{\max}$, every elliptic curve $W : \mathrm{WeierstrassCurve}\; K$ (`[W.IsElliptic]`), and every finite set of finite places $S$ with $\mathrm{ellipticBadPlaces}(W) \subseteq S$, there exists an explicit $K$-isomorphic $\mathcal{O}_K$-integral short Weierstrass model $W' = \mathrm{chg} \bullet W$ (`W'.IsShortNF`, `W'.IsIntegral (𝓞 K)`) satisfying

$$\max\bigl(h_K(W.j),\; \mathrm{ellipticLogMinDiscr}(W),\; h_K(W'.a_4),\; h_K(W'.a_6)\bigr) \;\le\; C(d_{\max}, \varepsilon)\, |\mathrm{discr}(K)|^{6+\varepsilon} \Bigl(\prod_{v \in S} N(v)\Bigr)^{5+\varepsilon}.$$

### Comparison to Prior Literature & Prerequisites

- **Prerequisite package**: This proof builds directly upon the field-uniform sub-exponential `abc` theorem established in `TruthMines.Results.UniformAbcAndHyperbolicSiegelSubexponential` (`FieldUniformSubexponentialAbc.lean`).
- **Advances over Fuchs–von Känel–Wüstholz (2011) and von Känel (2014)**: For genus $g = 1$ over an algebraic number field $K$ of degree $d = [K : \mathbb{Q}]$ ($\nu = 36 d^2$), setting $N_S = \prod_{v \in S} N(v)$, $\lambda_S = \log_2 h_S$ ($h_S$ the $S$-class number), and $\sigma = |S| + \lambda_S + 1$, von Känel (*J. Théor. Nombres Bordeaux* **26**, 2014, Theorem (i), extending Fuchs–von Känel–Wüstholz, *Acta Arithmetica* **148**, 2011) proves an effective Shafarevich height bound of the form
  $$(\nu \sigma)^{5 \nu \sigma} \cdot N_S^{18 d^2} \cdot |\mathrm{discr}(K)|^{9 d^2 (\lambda_S + 1)}.$$
  Our theorem `general_elliptic_polynomial_szpiro_and_effective_shafarevich` improves this bound in three ways:
  1. Eliminates the $(\nu \sigma)^{5 \nu \sigma}$ prefactor in $|S| + \log_2 h_S + 1$ and all dependence on class numbers and unit regulators;
  2. Lowers the exponent on $N_S = \prod_{v \in S} N(v)$ from $18 d^2$ down to the degree-independent universal exponent $5 + \varepsilon$;
  3. Lowers the exponent on $|\mathrm{discr}(K)|$ from $9 d^2 (\lambda_S + 1)$ down to the degree-independent, class-number-free universal exponent $6 + \varepsilon$.

## Supporting Infrastructure

1. **Reusable Classical Number-Field Bounds (`TruthMines/Core/NumberTheory/DedekindIdealAndDiscriminantBounds.lean`)**:
   - **Classical Bounded-Norm Dedekind Ideal Count** (`TruthMines.Core.card_nonzero_ideals_absNorm_le_mul_log_pow`): formalizes $\#\{J \trianglelefteq \mathcal{O}_K : 1 \le N(J) \le B\} \le B\,(1 + \log B)^{[K:\mathbb{Q}]-1}$ for every algebraic number field $K$ and $B \ge 1$.
   - **Classical Hensel Different Bounds & Serre's Dedekind–Hensel Discriminant Bound** (`TruthMines.Core.not_pow_mul_finrank_dvd_differentIdeal_int`, `TruthMines.Core.not_pow_ramification_dvd_differentIdeal_of_tame`, `TruthMines.Core.natAbs_discr_le_of_unramified_outside`, Serre 1981): for every extension $L / K$ of algebraic number fields of relative degree $m = [L : K]$ and absolute degree $n_L = [L : \mathbb{Q}]$ and every finite set $S$ of height-one primes of $\mathcal{O}_K$ such that every height-one prime $\mathfrak{P} \trianglelefteq \mathcal{O}_L$ dividing $\mathrm{differentIdeal}(\mathcal{O}_K, \mathcal{O}_L)$ with $\mathrm{heightOneCharPrime}(\mathfrak{P}) > m$ lies over a prime in $S$,
     $$|\mathrm{discr}(L)| \;\le\; m^{m n_L^2}\, |\mathrm{discr}(K)|^m \Bigl(\prod_{v \in S} N(v)\Bigr)^{m-1}.$$

2. **Load-Bearing $|\mathrm{discr}(F)|^{1+\varepsilon}$ Refinement of Field-Uniform Sub-Exponential `abc` (`LinearDiscriminantUniformAbc.lean`)**:
   - Refines `FieldUniformSubexponentialAbc.lean` via bounded-norm ideal counting, all-infinite-place Minkowski slack bucketing, and sub-power scale absorption to achieve $[F : \mathbb{Q}]\, h_F(x) \le |\mathrm{discr}(F)|^{1+\varepsilon} \exp(C(d_{\max}, \varepsilon)\, R_0 \log \log R_0 / \log R_0)$ ($R_0 = \max(\mathrm{logarithmicRadical}(x), 16)$) across $[F : \mathbb{Q}] \le d_{\max}$ (`linear_discriminant_uniform_abc_bound`, `linear_discriminant_uniform_abc_eps_subexponential`), supplying the $1 + \varepsilon$ discriminant exponent needed so that Serre's $|\mathrm{discr}(L)| \ll |\mathrm{discr}(K)|^6 N_S^5$ bound on the degree-$\le 6$ $2$-torsion splitting field $L / K$ produces the universal exponents $6 + \varepsilon$ and $5 + \varepsilon$.

3. **Local DVR Minimal Models, Class-Number-Free $\mathcal{O}_K$-Integral Short Weierstrass Models & $2$-Torsion Splitting Extensions (`WeierstrassMinimalDiscriminantAndModel.lean`)**:
   - Defines `localRingAtPlace`, `ellipticBadPlaces`, `ellipticLogRadConductor`, and `ellipticLogMinDiscr`, proves `ellipticLogMinDiscr_le_j_add_conductor`, constructs a class-number-free Minkowski $\mathcal{O}_K$-integral short normal form model (`exists_integral_shortNF_model_height_le`), and proves unramifiedness of the $2$-torsion splitting extension $L / K$ outside `ellipticBadPlaces W` for residue characteristic $p > [L : K]$ (`exists_twoTorsion_splitting_extension`).

## Module Architecture

| File | Main Definitions & Theorems | Role |
| :--- | :--- | :--- |
| [`../Core/NumberTheory/DedekindIdealAndDiscriminantBounds.lean`](../../Core/NumberTheory/DedekindIdealAndDiscriminantBounds.lean) | `TruthMines.Core.card_nonzero_ideals_absNorm_le_mul_log_pow`, `TruthMines.Core.not_pow_mul_finrank_dvd_differentIdeal_int`, `TruthMines.Core.not_pow_ramification_dvd_differentIdeal_of_tame`, `TruthMines.Core.natAbs_discr_le_of_unramified_outside` | Reusable formalization of classical $B(1 + \log B)^{[K:\mathbb{Q}]-1}$ Dedekind ideal counts and Serre–Dedekind–Hensel discriminant bounds |
| [`LinearDiscriminantUniformAbc.lean`](LinearDiscriminantUniformAbc.lean) | `exists_linear_discriminant_shell_pigeonhole`, `logHeight_pastenPsi_slack_bucketed_le`, `linear_discriminant_uniform_abc_bound`, `linear_discriminant_uniform_abc_eps_subexponential` | Load-bearing $|\mathrm{discr}(F)|^{1+\varepsilon}$ refinement of `TruthMines.Results.UniformAbcAndHyperbolicSiegelSubexponential` |
| [`WeierstrassMinimalDiscriminantAndModel.lean`](WeierstrassMinimalDiscriminantAndModel.lean) | `localRingAtPlace`, `ellipticBadPlaces`, `ellipticLogRadConductor`, `ellipticLogMinDiscr`, `ellipticLogMinDiscr_le_j_add_conductor`, `exists_integral_shortNF_model_height_le`, `exists_twoTorsion_splitting_extension` | Local valuation DVR minimal Weierstrass models, class-number-free Minkowski $\mathcal{O}_K$-integral short model, and $2$-torsion splitting-field unramifiedness |
| [`PolynomialSzpiroAndEffectiveShafarevich.lean`](PolynomialSzpiroAndEffectiveShafarevich.lean) | `general_elliptic_polynomial_szpiro_and_effective_shafarevich` | Unconditional class-number-free polynomial Szpiro and Effective Shafarevich theorem for general elliptic curves over bounded-degree number fields |
| [`Questions.lean`](Questions.lean) | `GeneralEllipticPolynomialSzpiroAndEffectiveShafarevich`, `UniformNumberFieldLinearSzpiroConjecture` | Statements and proofs of the settled effective Shafarevich theorem alongside the open uniform linear Szpiro–Frey conjecture |

## References

- C. Fuchs, R. von Känel, and G. Wüstholz, *"An effective Shafarevich theorem for elliptic curves"*, *Acta Arithmetica* **148**(2) (2011), 189–203.
- K. Győry and S. Le Fourn, *"Improved bounds for some $S$-unit equations"*, *Acta Arithmetica* **214** (2024), 311–326.
- M. Hindry and J. H. Silverman, *"The canonical height and integral points on elliptic curves"*, *Invent. Math.* **93**(2) (1988), 419–450.
- J.-P. Serre, *"Quelques applications du théorème de densité de Chebotarev"*, *Publ. Math. IHÉS* **54** (1981), 123–201.
- J. H. Silverman, *The Arithmetic of Elliptic Curves* (2nd ed.), GTM **106**, Springer (2009), Chapters VII–VIII.
- R. von Känel, *"An effective proof of the hyperelliptic Shafarevich conjecture"*, *J. Théor. Nombres Bordeaux* **26**(2) (2014), 507–530.

## Result Package Layout

This package follows the `TruthMines/Results/SzpiroAndEffectiveShafarevich/` specification/proof split:
[`Statement.lean`](Statement.lean) declares the public `Claim.*` propositions and supporting definitions, and [`Solution.lean`](Solution.lean) proves them with standard Lean kernel axioms only.

- `TruthMines.Results.SzpiroAndEffectiveShafarevich.Claim.generalEllipticPolynomialSzpiroAndEffectiveShafarevich` (proved in [`Solution.lean`](Solution.lean) as `TruthMines.Results.SzpiroAndEffectiveShafarevich.generalEllipticPolynomialSzpiroAndEffectiveShafarevich`)
