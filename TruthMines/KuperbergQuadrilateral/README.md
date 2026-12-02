# Kuperberg's quadrilateral conjecture: explicit `141 / 100` upper bound

## Main result

Every planar convex body $K \subset \mathbb{R}^2$ (compact, convex, with nonempty interior) is
contained in a quadrilateral $Q = \operatorname{convexHull}_{\mathbb{R}}\{v_1, v_2, v_3, v_4\}$
satisfying

$$\operatorname{Area}(Q) \le \frac{141}{100} \operatorname{Area}(K).$$

Lean 4 verifies this theorem without `sorry`, without `native_decide`, and using only the three
standard axioms (`propext`, `Classical.choice`, `Quot.sound`). The main declarations are:

- `TruthMines.KuperbergQuadrilateral.kuperberg_quadrilateral_bound`
- `TruthMines.KuperbergQuadrilateral.kuperberg_quadrilateral_beats_fodor_grundbacher`
- `TruthMines.KuperbergQuadrilateral.kuperbergQuadrilateral141Div100_proved`
- `TruthMines.KuperbergQuadrilateral.kuperbergQuadrilateralBeatsFodorGrundbacher_proved`

## Mathematical context

Chakerian and Lange (1971) proved that every planar convex body is contained in a quadrilateral of
area at most $\sqrt{2} \approx 1.41421356$ times its area. W. Kuperberg (1983) proved strict
inequality below $\sqrt{2}$ without an explicit constant and conjectured the sharp constant
$3 / \sqrt{5} \approx 1.34164$, attained by regular pentagons.

Fodor and Grundbacher (*Discrete Mathematics* 349(7), 115087, 2026; `arXiv:2506.05185`) proved the
first explicit global upper bound below $\sqrt{2}$, namely
$(1 - 2.6 \times 10^{-7}) \sqrt{2} \approx 1.41421319$. Vígh (`arXiv:2610.08168`, October 2026)
confirmed that Fodor and Grundbacher's bound remained the only explicit global improvement below
$\sqrt{2}$. Schubr (`10.5281/zenodo.24575634`, November 2026) established local stability near
affine-regular pentagons and bounds for restricted hexagon classes, leaving the global upper bound
unchanged.

The bound $141 / 100 = 1.41$ widens the gap below $\sqrt{2}$ from $3.68 \times 10^{-7}$ to
$4.21 \times 10^{-3}$, an improvement of more than 11,400 times.

## Proof structure

1. `PlanarArea.lean` proves exact 2D Lebesgue measure formulas on `ℝ × ℝ` for rectangles, lines,
   line-separated unions, triangles, and arbitrary quadrilaterals (`volume_quad_formula`), plus the
   measure-preserving continuous linear equivalence `euc2EquivProd` to `EuclideanSpace ℝ (Fin 2)`.
2. `MinQuadReduction.lean` proves existence of a minimum-area circumscribed quadrilateral by
   compactness, shows via boundary-midpoint perturbations that a non-triangular minimizer touches
   all four edge midpoints, normalizes the midpoint parallelogram to $[-1, 1]^2$ with quadrilateral
   area $8$, and establishes the Cross Lemma ($\forall p \in K', |p_1| \le 1 \lor |p_2| \le 1$).
3. `BoxAndTrapezoids.lean` constructs an oriented axis-aligned bounding box $[a_1, b_1] \times [a_2, b_2]$
   with touchpoints $(b_1, y_E), (x_N, b_2), (a_1, y_W), (x_S, a_2) \in K'$, proves the five-piece
   base area lower bound $(b_1 - a_1) + (b_2 - a_2)$, bounds the coupled NE and SE excess along
   $Y = y_E$ ($d_1 + d_2 \le D_0$), and proves the four-trapezoid touchpoint inequalities on
   $|y_E - m_y|$ and $|x_N - m_x|$.
4. `AffineCert.lean` implements sound, pure-kernel fixed-point 5-variable affine arithmetic (`IAF5`,
   scale $B = 2^{16}$) over a 1,188-leaf branch-and-bound certificate split into 26 `decide +kernel`
   subtrees, proving positivity of the corner-quadrilateral numerator polynomial (`QuadPolyPos`)
   across the feasible 5D domain.
5. `CornerQuad.lean` constructs the counter-clockwise corner quadrilateral $Q_{\mathrm{SW1}}$,
   proves its area formula and algebraic $y_E$-monotonicity, and derives the contradiction with
   minimality (`normalized_body_absurd`).
6. `MainBound.lean` and `Questions.lean` transport the `141 / 100` bound to
   `EuclideanSpace ℝ (Fin 2)`, prove strict separation from Fodor and Grundbacher's constant, and
   register the settled and open questions for `#frontier`.

## Verification

Run the Lean build and axiom check from the repository root:

```bash
lake build TruthMines
python3 tools/verify_lean.py --allow-no-theorems --timeout 900 --json TruthMines/KuperbergQuadrilateral/*.lean
```
