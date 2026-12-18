# Elliptic Curve Rank Growth (`o(log N_E)`), Uniform Rational Point Counts, and Degree-One Del Pezzo Bounds

Status: open

## Problem Statement

1. **Elliptic Curve Rank Growth Conjecture over $\mathbb{Q}$** (Mestre, *Progr. Math.* 38 (1983), 179–187; Brumer, *Invent. Math.* 109(3) (1992), 445–472; Heath-Brown, *Astérisque* 251 (1998), 13–30; Glas–Hochfilzer, `arXiv:2401.04759v1` (2024), Conjecture 1.1):
   Prove unconditionally that for every elliptic curve $E / \mathbb{Q}$ of conductor $N_E$,
   $$\operatorname{rank} E(\mathbb{Q}) = o(\log N_E) \quad \text{and} \quad |E(\mathbb{Q}) / 2 E(\mathbb{Q})| \ll_\varepsilon N_E^\varepsilon \quad (\forall \varepsilon > 0).$$
   Closest prior unconditional result: $\operatorname{rank} E(\mathbb{Q}) \le 0.5569 \log_2 |\Delta_E| + O(\omega(\Delta_E))$ via 2-descent and sub-Minkowski class-group 2-torsion bounds (Bhargava–Shankar–Taniguchi–Thorne–Tsimerman–Zhao, *J. Amer. Math. Soc.* 33(4) (2020), 1087–1099).

2. **Curve-Uniform Sub-Polynomial Rational Point Count on Smooth Planar Elliptic Curves over $\mathbb{Q}$** (Heath-Brown 1998; Glas–Hochfilzer `arXiv:2401.04759v1`, Proposition 1.4):
   Prove unconditionally that for every $\varepsilon > 0$, there exists $C_\varepsilon > 0$ independent of $E$ such that for every smooth projective genus-1 plane cubic / Weierstrass curve $E / \mathbb{Q}$ and every $B \ge 1$,
   $$\#\{P \in E(\mathbb{Q}) : H(P) \le B\} \le C_\varepsilon B^\varepsilon.$$
   Closest prior unconditional uniform bound: $O_\varepsilon(B^{2/3 + \varepsilon})$ (Heath-Brown, *Ann. of Math.* (2) 155(2) (2002), 553–595).

3. **Unconditional Uniform $O_\varepsilon(B^{2+\varepsilon})$ Bound for Smooth Degree-One Del Pezzo Surfaces over $\mathbb{Q}$** (Glas–Hochfilzer `arXiv:2401.04759v1`, Theorem 1.2 for $d = 1$):
   Deduce unconditionally across all smooth degree-1 del Pezzo surfaces $X : y^2 = x_2^3 + g(x_0, x_1) x_2 + h(x_0, x_1) \subset \mathbb{P}(1, 1, 2, 3)$ over $\mathbb{Q}$ that the rational point count off the 240 exceptional $(-1)$-curves is $O_\varepsilon(B^{2+\varepsilon})$ uniformly in the coefficients of $X$, improving Bhargava et al. / Helfgott–Venkatesh $O_X(B^{2.87})$ and Bonolis–Browning (*Ann. Sc. Norm. Super. Pisa* 24(1) (2023), 173–204) $O(B^{2.95}(\log B)^2)$, and supplying the smooth vertical elliptic fiber input needed for the sharp $O_{X,\varepsilon}(B^{1+\varepsilon})$ Manin bound in degree 1.

## Verified Progress & Route

- **Prior-art & non-overlap audit (`computation` & `argument`)**:
  - Verified zero overlap against all 41 published statements and all 60 standalone further theorems in `AndrewVSutherland/alpoge-anon-claude` (Apache-2.0), existing repository modules, and live registries.
- **Exact degree-$\le 4$ unramified halving-field reduction (`computation` & `argument`)**:
  - For $E : y^2 = x^3 + A x + B$ ($A, B \in \mathbb{Z}$, $\Delta_E = -16(4 A^3 + 27 B^2) \ne 0$) and $P = (u, v) \in E(\mathbb{Q})$ with $v \ne 0$, verified $(X^3 - 3 u X^2 - A X - A u - 2 B)^2 - 4 v^2(X^3 + A X + B) = (X - u)^2 H_u(X)$ where $H_u(X) = X^4 - 4 u X^3 - 2 A X^2 - (4 A u + 8 B) X + (A^2 - 4 B u)$, placing a halving point inside $K = \mathbb{Q}(\alpha)$ ($[K : \mathbb{Q}] \le 4$) without an extra quadratic extension.
  - Verified unramifiedness of $\mathbb{Q}(\alpha) / \mathbb{Q}$ at every prime $p \ge 7$ with $p \nmid (4 A^3 + 27 B^2)$ via $(\alpha - c)^{-1}$ ($c \in \{0, \dots, 4\}$) when $p \nmid s$ and via the $\beta$-quartic $Z^4 - 8 v Z^3 + 6(2 A u + 3 B) Z^2 - (4 A^3 + 27 B^2) = 0$ when $p \mid s$.
  - Galois cocycle injection $\sigma \mapsto \sigma Q - Q \in E(\overline{\mathbb{Q}})[2]$ bounds fibers by $4^{24}$, reducing $|E(\mathbb{Q}) / 2 E(\mathbb{Q})| \ll_\varepsilon N_E^\varepsilon$ to counting degree-$\le 4$ subfields of $\overline{\mathbb{Q}}$ unramified outside $30 N_E$.
- **Compact Lean 4 distillation over compiled `TruthMines.Core` (`argument`)**:
  - Combine compiled `TruthMines.Core.NumberTheory.Vojta.Unbounded.relativeJacobianBound` over $\mathbb{Q}$ with the dual-number minimal-polynomial derivative criterion (adapted with Apache-2.0 attribution from `AndrewVSutherland/alpoge-anon-claude`) for degree-$\le 4$ unramified field counting.
  - Combine compiled `TruthMines.Core.NumberTheory.ABC.abc.variants.lt_constant_mul` with the iterated duplication-polynomial evaluation determinant (`CanonicalHeightBounds`, Apache-2.0) and Heath-Brown's 10-monomial minor elimination (`arXiv:2401.04759v1` Lemma 4.2) to prove Lang's canonical height lower bound $\hat{h}(P) \ge c \log |\Delta_{\min}(E)|$, uniform torsion finiteness, Proposition 1.4, and Theorem 1.2 ($d = 1$).

- **2026-12-18T06:48Z (`w-7a2e`, `Lean`)**: Compiled all 4,993 `TruthMines.Core` prerequisites and completed + verified Module 1 `TruthMines/EllipticRankGrowthAndUniformPoints/DualNumberMinpolyRigidity.lean` (2,513 lines, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`, `verify_lean.py --compiled --require-compiled` PASS), proving `minpoly_dual_rigidity`, `minpoly_coeff_bounds_of_minimalFibre`, and `exists_minimal_fibre_generators`. Next: Module 2 `UnramifiedFieldCount.lean`.

## Ruled-Out Paths

- **Single-fiber 1D Vojta without `rank E(ℚ) = o(log N_E)` (`computation`)**: On near-nodal smooth degree-1 del Pezzo fibers $V^2 = U^3 + G_0 U + H_0$ ($|G_0| \sim B^4, |H_0| \sim B^6$), archimedean root proximity loses $2 \log B$ per point, confirming that resolving Conjecture 1.1 is strictly required to drop below $B^1$ on vertical smooth elliptic fibers.
- **Single-point field-uniform `abc` in varying splitting extensions (`argument`)**: Applying single-point Pasten-style number-field `abc` inside a degree-6 cross-ratio field $L$ places $|\operatorname{discr}(L)| \ll N_E^5$ linearly into the logarithmic height $h_L$, giving only $\exp(O(N_E^{5+\varepsilon}))$ coefficient bounds rather than $O_\varepsilon(N_E^\varepsilon)$ field counts; multi-point logarithmic Jacobian bounds over $\mathbb{Q}$ itself avoid any $|\operatorname{discr}(L)|$ loss.

---
# CLAIM
worker=w-7a2e
claimed_at=2026-12-18T06:30:12Z
expires_at=2026-12-18T08:30:12Z
last_worker=w-7a2e
