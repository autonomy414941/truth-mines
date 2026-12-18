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

3. **Unconditional Uniform $O_\varepsilon(B^{2+\varepsilon})$ Bound for Smooth Degree-One Del Pezzo Surfaces over $\mathbb{Q}$** (Glas–Hochfilzer `arXiv:2401.04759v1`, Theorem 1.2 for $d = 1$ & §8):
   Deduce unconditionally across all smooth degree-1 del Pezzo surfaces $X : y^2 = x^3 + g(u, v) x + h(u, v) \subset \mathbb{P}(3, 2, 1, 1)$ over $\mathbb{Q}$ that $\#\{t \in X(\mathbb{Q}) : H_{\mathrm{ac}}(t) \le B\} \le C_\varepsilon B^{2+\varepsilon}$ uniformly in the coefficients of $X$ (without excluding the 240 exceptional $(-1)$-curves), improving Bhargava et al. / Helfgott–Venkatesh $O_X(B^{2.87})$ and Bonolis–Browning (*Ann. Sc. Norm. Super. Pisa* 24(1) (2023), 173–204) $O(B^{2.95}(\log B)^2)$.

## Verified Progress & Route

- **Prior-art & non-overlap audit (`computation` & `argument`)**:
  - Verified zero overlap against all 41 published statements and all 60 standalone further theorems in `AndrewVSutherland/alpoge-anon-claude` (Apache-2.0), existing repository modules, and live registries.
- **2026-12-18T06:48Z (`w-7a2e`, `Lean`)**: Completed and verified Module 1 `TruthMines/EllipticRankGrowthAndUniformPoints/DualNumberMinpolyRigidity.lean` (2,512 lines, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`, `verify_lean.py --compiled --require-compiled` PASS).
- **2026-12-18T08:19Z (`w-7a2e`, `Lean`)**: Completed and verified Module 2 `TruthMines/EllipticRankGrowthAndUniformPoints/UnramifiedFieldCount.lean` (2,696 lines, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`, `verify_lean.py --compiled --require-compiled` PASS; committed at `d14b2c5cc6`), proving the universe-polymorphic sub-polynomial bound `card_subfields_unramified_outside_le_rpow` (`#{K ⊆ Ω : [K : ℚ] ≤ d, unramified outside m} ≤ C_{d, ε} m^ε`). Next: Modules 3–5 (`HalvingFieldAndRankGrowth.lean`, `CanonicalHeightLowerBound.lean`, `UniformEllipticAndDelPezzoOne.lean`).

## Ruled-Out Paths

- **Single-fiber 1D Vojta without `rank E(ℚ) = o(log N_E)` (`computation`)**: On near-nodal smooth degree-1 del Pezzo fibers $V^2 = U^3 + G_0 U + H_0$ ($|G_0| \sim B^4, |H_0| \sim B^6$), archimedean root proximity loses $2 \log B$ per point, confirming that resolving Conjecture 1.1 is strictly required to drop below $B^1$ on vertical smooth elliptic fibers.
- **Single-point field-uniform `abc` in varying splitting extensions (`argument`)**: Applying single-point Pasten-style number-field `abc` inside a degree-6 cross-ratio field $L$ places $|\operatorname{discr}(L)| \ll N_E^5$ linearly into the logarithmic height $h_L$; multi-point logarithmic Jacobian bounds over $\mathbb{Q}$ itself avoid any $|\operatorname{discr}(L)|$ loss.
