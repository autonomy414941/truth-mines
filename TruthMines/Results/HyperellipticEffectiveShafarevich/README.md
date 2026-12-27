# Class-Number-Free Polynomial Effective Hyperelliptic Shafarevich and Monic Discriminant Bounds

Pure-kernel Lean 4 formalization (`0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only) establishing unconditional, class-number-free, polynomial effective height bounds for general-genus hyperelliptic curves with a rational Weierstrass point (`odd_weierstrass_hyperelliptic_effective_shafarevich`) and for monic separable polynomials of $S$-unit discriminant (`monic_separable_sunit_discriminant_translation_bound`) over bounded-degree algebraic number fields.

## Main Results

1. **Class-Number-Free Polynomial Monic Discriminant Translation Theorem (`monic_separable_sunit_discriminant_translation_bound`)**:
   For every degree $n \ge 3$, field-degree bound $d_{\max} \in \mathbb{N}$, and $\varepsilon > 0$, setting $m_n = n(n - 1)(n - 2)$, there exists an explicit constant $C(n, d_{\max}, \varepsilon) > 0$ (independent of $K$, the class number $h_K$, the unit regulator $R_K$, $S_0$, $S$, $|S|$, and $f$) such that for every algebraic number field $K$ with $[K : \mathbb{Q}] \le d_{\max}$, every pair of finite place sets $S_0 \subseteq S$, and every monic separable polynomial $f \in K[X]$ of degree $n$ with $S_0$-integral coefficients (`∀ i, IsSIntegral S₀ (f.coeff i)`) and $S$-unit discriminant (`IsSUnit S f.discr`), there exists an $S_0$-integral translation $\tau \in K$ (`IsSIntegral S₀ τ`) satisfying

   $$\forall i \in \mathbb{N},\quad h_K\bigl((f \circ (X + \tau)).\mathrm{coeff}\;i\bigr) \;\le\; h_K(f.\mathrm{discr}) + C(n, d_{\max}, \varepsilon)\,|\mathrm{discr}(K)|^{m_n + \varepsilon} \Bigl(\prod_{v \in S} N(v)\Bigr)^{m_n - 1 + \varepsilon}.$$

2. **General-Genus Polynomial Effective Hyperelliptic Shafarevich Theorem (`odd_weierstrass_hyperelliptic_effective_shafarevich`)**:
   For every genus $g \ge 1$, field-degree bound $d_{\max} \in \mathbb{N}$, and $\varepsilon > 0$, setting $m_g = (2g + 1)(2g)(2g - 1)$, there exists an explicit constant $C(g, d_{\max}, \varepsilon) > 0$ (independent of $K$, $h_K$, the $S$-class number $h_S$, $R_K$, $S$, $|S|$, and $W$) such that for every algebraic number field $K$ with $[K : \mathbb{Q}] \le d_{\max}$, every finite set of places $S$, and every odd-degree Weierstrass hyperelliptic curve $W : \mathrm{OddHyperellipticCurve}\;K\;g$ ($Y^2 + Q(X) Y = P(X)$, $P$ monic of degree $2g + 1$, $\deg Q \le g$, representing hyperelliptic curves of genus $g$ over $K$ with a $K$-rational Weierstrass point at $\infty$) having good reduction outside $S$ (`W.HasGoodReductionOutside S`), there exists an explicit variable change $\mathrm{chg} : \mathrm{OddHyperellipticChange}\;K\;g$ such that $W' = \mathrm{chg} \bullet W$ is depressed ($Q' = 0$ and $P'.\mathrm{coeff}(2g) = 0$) and globally $\mathcal{O}_K$-integral (`W'.IsGlobalIntegral`) with

   $$\forall i \in \mathbb{N},\quad h_K(W'.P.\mathrm{coeff}\;i) \;\le\; C(g, d_{\max}, \varepsilon)\,|\mathrm{discr}(K)|^{m_g + \varepsilon} \Bigl(\prod_{v \in S} N(v)\Bigr)^{m_g - 1 + \varepsilon}.$$

### Comparison to Prior Literature & Prerequisites

- **Prerequisite packages**: Builds upon the $|\mathrm{discr}(F)|^{1+\varepsilon}$ field-uniform sub-exponential `abc` theorem and Serre–Dedekind–Hensel discriminant bounds in `TruthMines.Results.SzpiroAndEffectiveShafarevich` (`LinearDiscriminantUniformAbc.lean`) and `TruthMines.Core` (`DedekindIdealAndDiscriminantBounds.lean`).
- **Advances over von Känel (2014) and Győry (1984)**:
  - For monic separable polynomials $f \in \mathcal{O}_{K, S_0}[X]$ ($S_0 \subseteq S$, $\deg f = n \ge 3$) with $\Delta(f) \in \mathcal{O}_{K, S}^\times$ over a number field $K$ of degree $d = [K : \mathbb{Q}]$ ($\mu = 3 m_n d$, $N_S = \prod_{v \in S} N(v)$), von Känel (*J. Théor. Nombres Bordeaux* **26**, 2014, Proposition 5.1(i), p. 520, improving Győry, *J. Reine Angew. Math.* **346**, 1984, Theorem 7; see also Evertse–Győry, arXiv:2409.02627, 2024) established $h_K(f(X + \tau)) \le h_K(\Delta(f)) + (\mu(|S| + 1))^{4 \mu(|S| + 1)} N_S^{3 m_n d} |\mathrm{discr}(K)|^{m_n d}$. `monic_separable_sunit_discriminant_translation_bound` removes the super-exponential $(\mu(|S| + 1))^{4 \mu(|S| + 1)}$ prefactor in $|S|$, lowers the exponents on $N_S$ ($3 m_n d \to m_n - 1 + \varepsilon$) and $|\mathrm{discr}(K)|$ ($m_n d \to m_n + \varepsilon$), and retains the exact leading coefficient $1$ on $h_K(f.\mathrm{discr})$ together with $S_0$-integrality of $\tau$.
  - For hyperelliptic curves of genus $g \ge 1$ over $K$ with a $K$-rational Weierstrass point and good reduction outside $S$ ($\nu = 6 m_g d^2$, $\lambda_S = \log_2 h_S$, $\sigma = |S| + \lambda_S + 1$), von Känel (*J. Théor. Nombres Bordeaux* **26**, 2014, Theorem (i), p. 511) established the effective Shafarevich height bound $(\nu \sigma)^{5 \nu \sigma} N_S^{3 m_g d^2} |\mathrm{discr}(K)|^{\frac{3}{2} m_g d^2 (\lambda_S + 1)}$. `odd_weierstrass_hyperelliptic_effective_shafarevich` removes the $(\nu \sigma)^{5 \nu \sigma}$ prefactor and all dependence on class numbers $h_K, h_S$ and unit regulators, while lowering the exponents on $N_S$ ($3 m_g d^2 \to m_g - 1 + \varepsilon$) and $|\mathrm{discr}(K)|$ ($\frac{3}{2} m_g d^2 (\lambda_S + 1) \to m_g + \varepsilon$).

## Supporting Infrastructure

1. **Odd-Degree Weierstrass Hyperelliptic Models, Lockhart Discriminant & Good Reduction (`OddDegreeWeierstrassAndGoodReduction.lean`)**:
   - Formalizes `affineScalePoly`, `OddHyperellipticCurve K g`, Lockhart's odd-degree Weierstrass discriminant $\Delta = 2^{4g}\,\mathrm{discr}(P + Q^2 / 4)$ (Lockhart 1994), the `Group` and `MulAction` structure on `OddHyperellipticChange K g`, trace-centering and depression `toDepressedScale`, local good reduction `HasGoodReductionAt` / `HasGoodReductionOutside` (including residue characteristic $2$), and the all-genus Artin–Schreier witness `artinSchreierHyperellipticCurve_hasGoodReductionOutside`.

2. **Three-Root Splitting Subfields & Projective Root-Difference Invariants (`ThreeRootSplittingAndProjectiveInvariants.lean`)**:
   - Proves `finrank_le_factorial_of_isSplittingField`, bounds every $3$-root cross-ratio $(\alpha_1 - \alpha_3)/(\alpha_2 - \alpha_3)$ inside its degree-$\le m_n$ $3$-root subfield $L = K(\alpha_1, \alpha_2, \alpha_3)$ via local integral lifts and Serre's discriminant bound (`three_root_ratio_height_le_of_local_models`), and descends to $K$ via the projective invariants $\mathcal{J}_k(f_1) = c_k^{n(n-1)} / \Delta(f_1)^k \in K$ (`depressed_projective_invariants_height_bound`), avoiding full degree-$n!$ splitting-field discriminant blowup.

3. **Weighted Minkowski $\mathcal{O}_K$-Integral Depressed Model & Basis-Free Voronoi Covering Radius (`EffectiveHyperellipticShafarevich.lean`, `MonicPolynomialDiscriminantReduction.lean`)**:
   - Extracts a class-number-free $\mathcal{O}_K$-integral depressed hyperelliptic model via Minkowski's convex-body theorem on the weighted fractional ideal $\mathfrak{U} = \prod_v \mathfrak{p}_v^{-m_v}$ (`exists_integral_depressed_hyperelliptic_model_height_le`).
   - Proves a basis-free Euclidean covering radius bound for $\mathcal{O}_K$ via Voronoi nearest-lattice orthogonality and an aligned asymmetric Minkowski cylinder (`exists_ringOfIntegers_arch_approx`), combined with a coprime Dedekind ideal split $\mathfrak{D} + \mathfrak{N} = \mathcal{O}_K$ (`exists_sIntegral_trace_approx`).

## Module Architecture

| File | Main Definitions & Theorems | Role |
| :--- | :--- | :--- |
| [`OddDegreeWeierstrassAndGoodReduction.lean`](OddDegreeWeierstrassAndGoodReduction.lean) | `affineScalePoly`, `OddHyperellipticCurve`, `OddHyperellipticChange`, `HasGoodReductionOutside`, `artinSchreierHyperellipticCurve_hasGoodReductionOutside` | Odd-degree Weierstrass hyperelliptic models, Lockhart discriminant, variable-change group action, local good reduction, and all-genus non-vacuity witness |
| [`ThreeRootSplittingAndProjectiveInvariants.lean`](ThreeRootSplittingAndProjectiveInvariants.lean) | `finrank_le_factorial_of_isSplittingField`, `three_root_ratio_height_le_of_local_models`, `projectiveRootInvariant`, `depressed_projective_invariants_height_bound` | Degree-$\le m_n$ $3$-root subfield unramifiedness, cross-ratio height bounds, and descent of projective root-difference invariants to $K$ |
| [`EffectiveHyperellipticShafarevich.lean`](EffectiveHyperellipticShafarevich.lean) | `exists_integral_depressed_hyperelliptic_model_height_le`, `odd_weierstrass_hyperelliptic_effective_shafarevich` | Weighted Minkowski $\mathcal{O}_K$-integral depressed model extraction and general-genus polynomial Effective Hyperelliptic Shafarevich theorem |
| [`MonicPolynomialDiscriminantReduction.lean`](MonicPolynomialDiscriminantReduction.lean) | `exists_ringOfIntegers_arch_approx`, `exists_sIntegral_trace_approx`, `monic_separable_sunit_discriminant_translation_bound` | Basis-free Voronoi-cylinder $\mathcal{O}_K$ covering radius bound, coprime Dedekind ideal trace split, and polynomial monic discriminant translation theorem |
| [`Questions.lean`](Questions.lean) | `MonicSeparableSUnitDiscriminantTranslationBound`, `OddWeierstrassHyperellipticEffectiveShafarevich`, `LinearExponentMonicDiscriminantReductionConjecture` | Statements and proofs of the two settled theorems and Evertse–Győry Conjecture 4.7 |

## References

- J.-H. Evertse and K. Győry, *Discriminant Equations in Diophantine Number Theory*, New Mathematical Monographs **32**, Cambridge University Press (2017).
- J.-H. Evertse and K. Győry, *"General effective reduction theory of integral polynomials of given non-zero discriminant and its applications"*, arXiv:2409.02627 (2024).
- K. Győry, *"Effective finiteness theorems for polynomials with given discriminant and integral elements with given discriminant over finitely domains"*, *J. Reine Angew. Math.* **346** (1984), 54–100.
- P. Lockhart, *"On the discriminant of a hyperelliptic curve"*, *Trans. Amer. Math. Soc.* **342**(2) (1994), 729–752.
- J.-P. Serre, *"Quelques applications du théorème de densité de Chebotarev"*, *Publ. Math. IHÉS* **54** (1981), 123–201.
- R. von Känel, *"An effective proof of the hyperelliptic Shafarevich conjecture"*, *J. Théor. Nombres Bordeaux* **26**(2) (2014), 507–530.

## Result Package Layout

This package follows the `TruthMines/Results/HyperellipticEffectiveShafarevich/` specification/proof split:
[`Statement.lean`](Statement.lean) declares the public `Claim.*` propositions and supporting definitions, and [`Solution.lean`](Solution.lean) proves them with standard Lean kernel axioms only.

Supporting definitions also live in [`Statement/OddCurveModel.lean`](Statement/OddCurveModel.lean).

- `TruthMines.Results.HyperellipticEffectiveShafarevich.Claim.monicSeparableSUnitDiscriminantTranslationBound` (proved in [`Solution.lean`](Solution.lean) as `TruthMines.Results.HyperellipticEffectiveShafarevich.monicSeparableSUnitDiscriminantTranslationBound`)
- `TruthMines.Results.HyperellipticEffectiveShafarevich.Claim.oddWeierstrassHyperellipticEffectiveShafarevich` (proved in [`Solution.lean`](Solution.lean) as `TruthMines.Results.HyperellipticEffectiveShafarevich.oddWeierstrassHyperellipticEffectiveShafarevich`)
