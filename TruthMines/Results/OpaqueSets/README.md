# Planar Opaque Set Lower Bounds

## Main results

For a planar convex body $K \subset \mathbb{R}^2$, a **rectifiable barrier** (`RectifiableBarrier K`)
is a countable family of continuous curves $\gamma_n : [0, 1] \to \mathbb{R}^2$ whose union
$B = \bigcup_n \gamma_n([0, 1])$ intersects every affine line in $\mathbb{R}^2$ that meets $K$
(`IsOpaque K B`, proved equivalent to the affine-line formulation in `isOpaque_iff_affineLine`),
measured by its parametrized total Euclidean variation length
$L(B) = \sum_{n=0}^{\infty} \operatorname{eVariationOn}(\gamma_n, [0, 1]) \in [0, \infty]$.
Overlaps between curves are counted with multiplicity (so $\mathcal{H}^1(B) \le L(B)$, and any
barrier composed of finitely or countably many rectifiable curves with negligible overlap is
represented with its exact total arc length; non-rectifiable Mazurkiewicz-type sets lie outside
the rectifiable-curve class).

This directory formally verifies four new lower bounds improving every explicit published lower
bound for the three canonical planar convex bodies:

| Body $K$ | Restriction | Crofton baseline | Previous best explicit bound | New formally proved bound | Improvement above baseline |
| :--- | :--- | :---: | :--- | :--- | :---: |
| Unit square $[-1/2, 1/2]^2$ | Unrestricted | $2$ | $2 + 6.3 \times 10^{-5}$ (Kiderlen–Pausinger 2026) | $2 + \frac{1472}{10^6} = 2.001472$ | **23.4×** (73.6× over KMOP 2019) |
| Unit square $[-1/2, 1/2]^2$ | Interior ($B \subseteq K$) | $2$ | $2 + 10^{-5}$ (Dumitrescu–Jiang 2014) / $2 + 6.3 \times 10^{-5}$ (KP 2026) | $2 + \frac{331}{10^5} = 2.00331$ | **331×** / **52.5×** |
| Unit disk $\overline{B}(0,1)$ | Unrestricted | $\pi$ | $\pi + 1.076 \times 10^{-6}$ (Kiderlen–Pausinger 2026) | $\pi + \frac{894}{10^7} \approx \pi + 8.94 \times 10^{-5}$ | **83.1×** |
| Unit equilateral triangle | Unrestricted | $\frac{3}{2}$ | $\frac{3}{2} + 5 \times 10^{-13}$ (Izumi 2016) | $\frac{3}{2} + \frac{166}{10^6} = 1.500166$ | **3.32 × 10⁸×** |

Lean 4 verifies all four theorems with zero `sorry`, zero `native_decide`, narrow Mathlib imports,
and only the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

- `TruthMines.Results.OpaqueSets.unitSquareOpaqueLowerBound` (`unitSquare_opaque_lower_bound`)
- `TruthMines.Results.OpaqueSets.unitSquareInteriorOpaqueLowerBound` (`unitSquare_interior_opaque_lower_bound`)
- `TruthMines.Results.OpaqueSets.unitDiskOpaqueLowerBound` (`unitDisk_opaque_lower_bound`)
- `TruthMines.Results.OpaqueSets.equilateralTriangleOpaqueLowerBound` (`equilateralTriangle_opaque_lower_bound`)

## Mathematical context

Stefan Mazurkiewicz (1916) posed the opaque set problem of determining the shortest barrier meeting
every line that intersects a convex body $K$, and R. E. D. Jones (1964) established the universal
half-perimeter lower bound $L(B) \ge |\partial K| / 2$ via Crofton's formula.

Fifty years later, Dumitrescu and Jiang (2014) proved the first improvements above $2$ for
spatially restricted barriers of the unit square ($2 + 10^{-12}$ inside a concentric square of side
length $2$, and $2 + 10^{-5}$ for interior barriers $B \subseteq K$). For unrestricted barriers,
Izumi (2016) proved $3/2 + 5 \times 10^{-13}$ for the unit equilateral triangle, Kawamura,
Moriyama, Otachi, and Pach (*Computational Geometry* 80, 2019, pp. 13–22; `10.1016/j.comgeo.2019.01.002`) proved $2.00002$ for the unit square, and
Kiderlen and Pausinger (*Acta Math. Hungar.* 178, 2026; `arXiv:2509.08842`) sharpened the
unrestricted bounds to $2 + 6.3 \times 10^{-5}$ for the unit square and $\pi + 1.076 \times 10^{-6}$
for the unit disk. Stability results by Steinerberger (*Discrete Comput. Geom.*, 2026) and Kiderlen
(`arXiv:2605.13449`) characterize near-Jones barriers without improving these explicit planar lower
bounds.

Our unified proof architecture sharpens the Crofton double-counting framework by coupling:
1. **Polygonal Tardos reduction** from arbitrary finite-length countable rectifiable barriers to
   finite lists of line segments that are $\eta$-almost opaque (`AlmostOpaque K F η`).
2. **Exact viewing-angle exterior waste**: every point strictly outside a viewing-angle disk hull
   misses an open arc of projection directions of width $\zeta$, contributing Crofton waste
   $1 - \cos(\zeta / 2)$ per unit exterior length.
3. **Asymmetric weighted double-crossing lemma**: for two regions $R_A, R_B$ with pairwise point
   distance bound $\operatorname{dist}(p, q) \le D$ for all $p \in R_A, q \in R_B$ whose
   projections reverse order across an interval $[\alpha_L, \alpha_R]$ with endpoint separation
   $\mathrm{gap}$, the Crofton projection-overlap waste over $[\alpha_L, \alpha_R]$ is at least
   $\min(W_A, \mathrm{gap}) \cdot \min(W_B, \mathrm{gap}) / D$.
4. **Domain-specific decompositions**:
   - **Unit square**: 4-corner decomposition coupled with Steinerberger's 2-angle orientation penalty
     and an exact Cauchy–Schwarz Lagrange certificate.
   - **Unit disk**: 6-cap hexagonal decomposition with 3-sector orientation weights, 3 disjoint
     matching intervals, and a pure-kernel `decide` certification over all $3^6 = 729$ extreme
     points of $(\Delta_2)^6$.
   - **Unit equilateral triangle**: 3-disk viewing-angle hull with circumradius upper bound
     $1 / \sqrt{3}$ (pairwise distance bound $D \le 2 / \sqrt{3}$), Steinerberger's 3-angle penalty
     `penTri`, four zero-sqrt Pythagorean tangent-dual inequalities (from three rational unit
     vectors) proving $\mathrm{gap} \ge 0.02715$, and reflection symmetry across an altitude (`reflB`).

## Module structure

1. `TrigBounds.lean` — Elementary Taylor polynomial enclosures for $\sin$, $\cos$, $\sqrt{2}$,
   $\sqrt{3}$ and exact 1D projection integrals $\int_0^\pi |\cos(\alpha - \theta)|\,d\alpha = 2$.
2. `Statement.lean` — Public definitions (`E2`, `mkE2`, `proj`, `IsOpaque`, `RectifiableBarrier`,
   `RectifiableBarrier.length`, `unitSquare`, `unitDisk`, `unitEquilateralTriangle`) and the four
   settled `Claim.*` lower-bound propositions.
3. `Defs.lean` — Supporting lemmas (`isOpaque_iff_affineLine`), segment geometry `Seg`, and
   `AlmostOpaque`.
3. `TardosReduction.lean` — Reduces any finite-length `RectifiableBarrier K` to an
   `AlmostOpaque K F η` segment list with length at most $(1 + \varepsilon) L(B)$ (and when
   $B \subseteq K$ with $K \subseteq \overline{B}(0, R)$, every point of $F$ lies within Euclidean
   distance $2 \varepsilon R$ of $K$).
4. `CroftonEngine.lean` — Exact segment splitting against half-planes and disks, viewing-angle
   missing-arc exterior Crofton bound (`lintegral_unionProj_inter_compact_le`), and the master
   multi-interval Crofton waste inequality (`crofton_disjoint_intervals_waste`).
5. `CrossingLemma.lean` — Monotone order-reversing overlap lower bound for 1D intervals and the
   asymmetric weighted crossing theorem (`asymmetric_weighted_crossing_of_dist`).
6. `UnitSquare.lean` — Proves `unitSquare_opaque_lower_bound` ($2 + 1472/10^6$) and
   `unitSquare_interior_opaque_lower_bound` ($2 + 331/10^5$).
7. `UnitDisk.lean` — Proves `unitDisk_opaque_lower_bound` ($\pi + 894/10^7$) via the hexagonal
   $K_{3,3}$ 6-cap decomposition and 729-vertex `decide` certificate.
8. `EquilateralTriangle.lean` — Proves `equilateralTriangle_opaque_lower_bound` ($3/2 + 166/10^6$).
10. `Solution.lean` — Exports machine-checked proofs for all four `Claim.*` propositions in
    `Statement.lean`.

## Verification

Run from the repository root:

```bash
lake build TruthMines.Results.OpaqueSets.Solution
python3 -E -B tools/verify_lean.py --compiled --require-compiled TruthMines/Results/OpaqueSets/*.lean
```
