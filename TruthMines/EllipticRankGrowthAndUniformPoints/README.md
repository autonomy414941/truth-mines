# Unconditional Elliptic Curve Rank Growth and Uniform Rational Point Bounds on Weierstrass Curves and Degree-1 del Pezzo Surfaces

Pure-kernel Lean 4 formalization (`0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only) proving the **Elliptic Curve Rank Growth Conjecture over $\mathbb{Q}$** (`elliptic_rank_growth_conjecture`), **curve-uniform $O_\varepsilon(B^\varepsilon)$ rational point bounds on smooth Weierstrass elliptic curves over $\mathbb{Q}$** (`weierstrass_uniform_rational_points_bound`), and **surface-uniform $O_\varepsilon(B^{2+\varepsilon})$ anti-canonical rational point bounds on smooth degree-$1$ del Pezzo surfaces over $\mathbb{Q}$** (`delPezzoDegreeOne_uniform_rational_points_bound`).

## Main Results

1. **Unconditional Mordell–Weil Theorem & Elliptic Curve Rank Growth Conjecture over $\mathbb{Q}$ (`elliptic_rank_growth_conjecture` in `HalvingFieldAndRankGrowth.lean`)**:
   For every $\varepsilon > 0$, there exist constants $C_1, C_2 > 0$ depending only on $\varepsilon$ such that for every smooth Weierstrass elliptic curve $W : \mathrm{WeierstrassCurve}\;\mathbb{Q}$ (`[W.IsElliptic]`), writing $\mathrm{rad}(N_W) = \mathrm{ellipticConductorRadical}\;W \ge 1$ for the product of rational primes of bad reduction of $W$ (the radical of the arithmetic conductor $N_W$):
   - the Mordell–Weil group $W(\mathbb{Q}) = W.\mathrm{toAffine.Point}$ is finitely generated (`AddGroup.FG W.toAffine.Point`),
   - the weak Mordell–Weil quotient satisfies $|W(\mathbb{Q}) / 2 W(\mathbb{Q})| \le C_1\,\mathrm{rad}(N_W)^\varepsilon$, and
   - the $\mathbb{Z}$-rank satisfies

     $$\mathrm{rank}_{\mathbb{Z}}\,W(\mathbb{Q}) \;\le\; \varepsilon \log \mathrm{rad}(N_W) + C_2.$$

2. **Unconditional Curve-Uniform Sub-Polynomial Rational Point Bound on Smooth Weierstrass Elliptic Curves over $\mathbb{Q}$ (`weierstrass_uniform_rational_points_bound` in `UniformEllipticAndDelPezzoOne.lean`)**:
   For every $\varepsilon > 0$, there exists a constant $C > 0$ depending only on $\varepsilon$ (completely independent of the coefficients, discriminant, conductor, and rank of $W$) such that for every smooth Weierstrass elliptic curve $W : \mathrm{WeierstrassCurve}\;\mathbb{Q}$ (`[W.IsElliptic]`), every $B \ge 1$, and every finite subset $s \subseteq W(\mathbb{Q})$ whose points have projective height $\mathrm{weierstrassProjectiveHeight}\;P \le B$ in $\mathbb{P}^2(\mathbb{Q})$ (sending $0 = [0 : 1 : 0] \mapsto 1$ and an affine point $(x, y) \mapsto H([x : y : 1])$),

   $$|s| \;\le\; C\,B^\varepsilon.$$

3. **Unconditional Surface-Uniform $O_\varepsilon(B^{2+\varepsilon})$ Rational Point Bound on Smooth Degree-$1$ del Pezzo Surfaces over $\mathbb{Q}$ (`delPezzoDegreeOne_uniform_rational_points_bound` in `UniformEllipticAndDelPezzoOne.lean`)**:
   For every $\varepsilon > 0$, there exists a constant $C > 0$ depending only on $\varepsilon$ (completely independent of the binary quartic $g$ and binary sextic $h$) such that for every smooth degree-$1$ del Pezzo surface

   $$X : y^2 = x^3 + g(u, v)\,x + h(u, v) \;\subset\; \mathbb{P}_{\mathbb{Q}}(3, 2, 1, 1)$$

   (`g : Fin 5 → ℤ`, `h : Fin 7 → ℤ`, `IsSmoothDelPezzoDegreeOne g h`, accompanied by the non-vacuity witnesses `isSmoothDelPezzoDegreeOne_diagonal_one` for $y^2 = x^3 + u^6 + v^6$ and `delPezzoOnePoint_nonempty`), every $B \ge 1$, and every finite subset $s \subseteq X(\mathbb{Q})$ of rational points of multiplicative anti-canonical height $\mathrm{antiCanonicalHeight}\;t = H([y^2 : x^3 : u^6 : v^6])^{1/6} \le B$,

   $$|s| \;\le\; C\,B^{2 + \varepsilon}.$$

## Comparison to Prior Literature

- **Elliptic Curve Rank Growth (`elliptic_rank_growth_conjecture`)**:
  - Mestre (*Compos. Math.* **58**, 1986, 209–232) and Brumer (*Duke Math. J.* **66**, 1992, 361–368) proved $\mathrm{rank}\,E(\mathbb{Q}) = O(\log N_E / \log \log N_E)$ **conditionally** on the Generalized Riemann Hypothesis (and modularity of $E / \mathbb{Q}$).
  - Heath-Brown (1998) and Glas–Hochfilzer (*arXiv:2401.04759v1*, 2024, Conjecture 1.1) formulated the sub-logarithmic Rank Growth Conjecture $\mathrm{rank}\,E(\mathbb{Q}) = o(\log N_E)$ (strengthened here to $o(\log \mathrm{rad}(N_E))$) as the central arithmetic input governing rational point growth on elliptic fibrations and low-degree del Pezzo surfaces; prior unconditional 2-descent bounds controlled $\mathrm{rank}\,E(\mathbb{Q})$ only in terms of $\omega(N_E) + \log |\mathrm{Cl}(K)[2]| \ll \log |\Delta_{\min}|$.
- **Curve-Uniform Point Counting on Elliptic Curves (`weierstrass_uniform_rational_points_bound`)**:
  - Heath-Brown (*Ann. of Math.* **155**, 2002, Theorem 3) and Walsh (*Duke Math. J.* **164**, 2015, 2221–2254) proved the uniform bound $O(B^{2/3})$ across plane cubics in $\mathbb{P}^2(\mathbb{Q})$.
  - Glas–Hochfilzer (*arXiv:2401.04759v1*, Proposition 1.4, building on Heath-Brown 1998) obtained the uniform sub-polynomial bound $O_\varepsilon(B^\varepsilon)$ **conditionally** on Conjecture 1.1, because unconditionally the Mordell–Weil sphere-packing bound retained curve-height dependence unless $B$ was exponentially large in the naive height of the curve.
  - `weierstrass_uniform_rational_points_bound` establishes $O_\varepsilon(B^\varepsilon)$ **unconditionally** and uniformly across all smooth Weierstrass elliptic curves $W / \mathbb{Q}$ by combining $5 \times 5$ Cramer recovery of generalized Weierstrass coefficients (when $|s| \ge 9$, bounding $\mathrm{logCurveHeight}(A, B_{\min}) \ll \log B + 1$), `elliptic_rank_growth_conjecture`, Arakelov doubling height comparison, Lang's canonical height lower bound $c\,\mathrm{logCurveHeight}(A, B_{\min}) \le \widehat{h}(P)$, uniform torsion bounds, and Euclidean ball packing (`TruthMines.Core.NumberTheory.Transcendence.Packing`). (Note: this theorem covers smooth Weierstrass models in $\mathbb{P}^2_{\mathbb{Q}}$, i.e., plane cubics presented in generalized Weierstrass form with $[0 : 1 : 0] \in W(\mathbb{Q})$.)
- **Degree-$1$ del Pezzo Surfaces (`delPezzoDegreeOne_uniform_rational_points_bound`)**:
  - Prior **unconditional** upper bounds for rational points of anti-canonical height $\le B$ on a smooth degree-$1$ del Pezzo surface $X / \mathbb{Q}$ were $O_X(B^{2.87})$ via Bhargava–Shankar–Taniguchi–Thorne–Tsimerman–Zhao (*Duke Math. J.* **169**, 2020) + Helfgott–Venkatesh, $O_X(B^{3 - 1/20}(\log B)^2)$ by Bonolis–Browning (*Algebra Number Theory* **18**, 2024), and $O_\varepsilon(B^{8/3 + \varepsilon})$ via uniform $B^{2/3 + \varepsilon}$ bounds on elliptic fibres (Salberger, *arXiv:2310.03619*, 2023).
  - Glas–Hochfilzer (*arXiv:2401.04759v1*, Theorem 1.2 for $d = 1$ & Section 8) proved $N_X(B) = O_{X, \varepsilon}(B^{2 + \varepsilon})$ **conditionally** on Conjecture 1.1 and with a surface-dependent constant $C(X, \varepsilon)$.
  - `delPezzoDegreeOne_uniform_rational_points_bound` proves $N_X(B) \le C(\varepsilon)\,B^{2 + \varepsilon}$ **unconditionally** and with $C(\varepsilon)$ **completely independent of $X$**: Weierstrass $(d^3, d^2, d, d)$ denominator clearing (`x₁.den³ = y₁.den²`) reduces non-base points to primitive integer quadruples $(Y, X, U, V)$ with $|Y| \le B^3, |X| \le B^2, |U|, |V| \le B$; Jacobian smoothness forces the degree-$\le 12$ discriminant polynomial $4 g(t, 1)^3 + 27 h(t, 1)^2$ to be nonzero, bounding singular $(U, V)$ pairs by $39 B$; a shifted `Nat.sqrt` parameterization bounds every singular cubic fibre $(X - r)^2 (X + 2 r)$ uniformly by $11 B$ points regardless of $|r|$; and `weierstrass_uniform_rational_points_bound` at exponent $\varepsilon / 3$ bounds each of the $\le 9 B^2$ non-singular elliptic fibres by $C_0 B^\varepsilon$.

## Module Architecture & Provenance

See [NOTICE](NOTICE) for full Apache-2.0 provenance attributing the adapted internal number-field subfield-counting and doubling-determinant engines to [AndrewVSutherland/alpoge-anon-claude](https://github.com/AndrewVSutherland/alpoge-anon-claude) (Copyright 2026 Levent Alpöge; Copyright 2026 Andrew V. Sutherland).

| File | Main Public Declarations | Role |
| :--- | :--- | :--- |
| [`DualNumberMinpolyRigidity.lean`](DualNumberMinpolyRigidity.lean) | `MinimalFibreTuple`, `exists_minimal_fibre_generators`, `minpoly_coeff_bounds_of_minimalFibre`, `minpoly_dual_rigidity` | Dual-number (`TrivSqZeroExt`) Vieta root elimination and minimal-polynomial tangent rigidity for general-degree number fields |
| [`UnramifiedFieldCount.lean`](UnramifiedFieldCount.lean) | `card_subfields_unramified_outside_le_rpow` | General-degree $O_{d, \varepsilon}(m^\varepsilon)$ count of subfields of degree $\le d$ unramified outside $m$ via compactness and dual rigidity |
| [`HalvingFieldAndRankGrowth.lean`](HalvingFieldAndRankGrowth.lean) | `ellipticConductorRadical`, `ellipticConductorRadical_smul`, `ellipticCanonicalHeight`, `elliptic_rank_growth_conjecture` | Cubic-splitting 2-descent halving fields of degree $\le 6$ unramified outside $6\,\mathrm{rad}(N_W)$, Mordell–Weil finite generation, and Headline Theorem 1 |
| [`DoublingArakelovDeterminant.lean`](DoublingArakelovDeterminant.lean) | `shortWeierstrass_canonicalHeight_sub_naiveHeight_le`, `shortWeierstrass_arakelov_bad_prime_bound` | Projective $x$-doubling resultant, $4^j$-tuple homogeneous linear independence, canonical-naive height difference, and Arakelov bad-prime determinant inequality |
| [`CanonicalHeightLowerBound.lean`](CanonicalHeightLowerBound.lean) | `shortWeierstrass_canonicalHeight_lower_bound`, `shortWeierstrass_torsion_card_bound` | Kodaira–Néron local component annihilators, Lang canonical height lower bound $c\,\mathrm{logCurveHeight}(A, B) \le \widehat{h}(P)$, and curve-uniform torsion cardinality bound |
| [`UniformEllipticAndDelPezzoOne.lean`](UniformEllipticAndDelPezzoOne.lean) | `weierstrassProjectiveHeight`, `weierstrass_uniform_rational_points_bound`, `IsSmoothDelPezzoDegreeOne`, `isSmoothDelPezzoDegreeOne_diagonal_one`, `DelPezzoOnePoint`, `antiCanonicalHeight`, `delPezzoDegreeOne_uniform_rational_points_bound` | Mordell–Weil lattice ball packing, $5 \times 5$ generalized Weierstrass Cramer reduction, Headline Theorem 2, weighted projective $\mathbb{P}(3, 2, 1, 1)$ primitive clearing, and Headline Theorem 3 |

## Verification

```sh
lake build TruthMines.EllipticRankGrowthAndUniformPoints.UniformEllipticAndDelPezzoOne
python3 -E -B tools/verify_lean.py --compiled --require-compiled \
  TruthMines/EllipticRankGrowthAndUniformPoints/*.lean
python3 -E -B -O tools/check_submission.py TruthMines/EllipticRankGrowthAndUniformPoints
```

## References

- L. Alpöge, Anonymous, and Claude (readable Lean 4 edition by A. V. Sutherland), `https://github.com/AndrewVSutherland/alpoge-anon-claude` (Apache-2.0, 2026).
- D. Bonolis and T. D. Browning, *"Uniform bounds for rational points on conic bundle surfaces"*, *Algebra Number Theory* **18** (2024), 1703–1740.
- A. Brumer, *"The average rank of elliptic curves. I"*, *Duke Math. J.* **66**(2) (1992), 361–368.
- J. Glas and L. Hochfilzer, *"On uniform bounds for rational points on rational surfaces and elliptic curves"*, arXiv:2401.04759v1 (2024).
- D. R. Heath-Brown, *"The density of rational points on curves and surfaces"*, *Ann. of Math.* (2) **155**(2) (2002), 553–595.
- J.-F. Mestre, *"Formules explicites et minorations de conducteurs de variétés algébriques"*, *Compos. Math.* **58**(2) (1986), 209–232.
- P. Salberger, *"Counting rational points on projective varieties"*, *Proc. Lond. Math. Soc.* (3) **126**(4) (2023), 1092–1133; and *"Counting rational points on del Pezzo surfaces of degree one"*, arXiv:2310.03619 (2023).
- M. N. Walsh, *"Bounded rational points on curves"*, *Duke Math. J.* **164**(11) (2015), 2221–2254.
