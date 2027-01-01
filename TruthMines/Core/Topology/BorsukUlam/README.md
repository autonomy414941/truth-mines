# Tucker's Lemma, Borsuk–Ulam, Lusternik–Schnirelmann, and Ham Sandwich Theorems

This package formalizes the combinatorial Tucker lemma in arbitrary finite dimension,
the Borsuk–Ulam theorem and its equivalent odd-map formulations (including coordinate-free
statements for arbitrary finite-dimensional real inner product and normed spaces), the
Lusternik–Schnirelmann closed and open covering theorems, and the Ham Sandwich theorem
(in measure-theoretic, Lebesgue-volume, and discrete finite-point-set forms), following
J. Matoušek, *Using the Borsuk–Ulam Theorem*, Chapters 2–3.

## Reuse and Gap in Mathlib v4.35.0 and `TruthMines/Core/`

This package builds directly on Mathlib v4.35.0 without duplicating existing definitions
or lemmas:

- **Spheres and Euclidean spaces**: uses Mathlib's `Metric.sphere`, `EuclideanSpace ℝ (Fin n)`,
  `stdOrthonormalBasis`, `InnerProductSpace`, and `Module.finrank` directly.
- **Distance and compactness**: uses `Metric.infDist`, `IsCompact.exists_isMinOn`,
  `IsCompact.tendsto_subseq`, and `isCompact_sphere`.
- **Measure theory**: uses `MeasureTheory.Measure`, `IsFiniteMeasure`,
  `tendsto_integral_of_dominated_convergence`, `Measure.addHaar_submodule`, and
  `Metric.measure_ball_pos` directly.

Mathlib v4.35.0 and `TruthMines/Core/` previously contained no Tucker's lemma,
Borsuk–Ulam theorem, Lusternik–Schnirelmann covering theorem, or Ham Sandwich theorem.
Unlike the cubical Sperner triangulation in `TruthMines/Core/Topology/BrouwerFixedPoint.lean`
(which triangulates $[0,1]^d$ without antipodal symmetry), Tucker's lemma requires an
antipodally symmetric triangulation of $[-m, m]^n$, realized here via the reflected Kuhn
triangulation (`ReflectedSimplex`).

## Modules

| Module | Contents |
|---|---|
| `Tucker.lean` | Reflected Kuhn triangulation `ReflectedSimplex n m` of $\{-(m+1),\dots,m+1\}^n$ and a constructive parity/involution proof (Freund–Todd 1981) of Tucker's combinatorial lemma in reflected-simplex, cubical-grid (`Bool × Fin n` and integer-label), and octahedral forms. |
| `BorsukUlam.lean` | Boundary-odd cube zero theorem deduced from `tucker_grid`, the Borsuk–Ulam antipodal coincidence and odd-map theorems on $S^n$, non-existence of continuous odd maps $S^n \to \mathbb{R}^n \setminus \{0\}$ and $S^n \to S^{n-1}$, and coordinate-free versions for spheres of any radius $r > 0$ in finite-dimensional real inner product spaces $E$ and normed spaces $F$ with $\operatorname{finrank}_\mathbb{R} F < \operatorname{finrank}_\mathbb{R} E$. |
| `LusternikSchnirelmann.lean` | Closed-cover and open-cover Lusternik–Schnirelmann theorems for spheres `Metric.sphere (0 : E) r` ($r > 0$, $\operatorname{finrank}_\mathbb{R} E = n + 1$) covered by $n + 1$ sets, plus ambient-space versions. |
| `HamSandwich.lean` | Measure-theoretic Ham Sandwich theorem for $n$ finite Borel measures on $\mathbb{R}^n$ vanishing on every affine hyperplane, Lebesgue-volume corollary for $n$ sets of finite volume, and discrete Ham Sandwich theorem for $n$ finite point sets (via $\varepsilon$-ball smoothing and compactness, with no general-position assumption). |

## Key Declarations

| Declaration | Module | Reference | Summary |
|---|---|---|---|
| `ReflectedSimplex` | `Tucker` | Freund–Todd (1981) | $k$-simplex ($0 \le k \le n$) in the orthant-reflected Kuhn triangulation of $\{-(m+1),\dots,m+1\}^n$. |
| `tucker_reflectedSimplex` | `Tucker` | Freund–Todd (1981); Matoušek Thm. 2.3.1 | Any boundary-antipodal labeling of $\{-(m+1),\dots,m+1\}^n$ by $\operatorname{Bool} \times \operatorname{Fin} n$ has a reflected simplex with opposite labels. |
| `tucker_grid`, `tucker_grid_int` | `Tucker` | Matoušek §2.3, Thm. 2.3.1 | Cubical-grid Tucker's lemma at arbitrary resolution $m > 0$ (signed-index and integer-label forms). |
| `tucker_octahedral` | `Tucker` | Matoušek §2.3 | Octahedral Tucker's lemma on $\{-1, 0, 1\}^{n+1} \setminus \{0\}$ with labels in $\{\pm 1, \dots, \pm n\}$. |
| `exists_zero_of_continuousOn_cube_odd_boundary` | `BorsukUlam` | Matoušek §2.1 | Continuous $g : [-1, 1]^n \to \mathbb{R}^n$ odd on $\partial([-1, 1]^n)$ has a zero in $[-1, 1]^n$. |
| `borsuk_ulam_sphere`, `borsuk_ulam_euclidean` | `BorsukUlam` | Borsuk (1933); Matoušek Thm. 2.1.1 (BU1a) | Every continuous $f : S^n \to \mathbb{R}^n$ satisfies $f(-x) = f(x)$ for some $x \in S^n$. |
| `exists_zero_of_continuous_odd_sphere` | `BorsukUlam` | Matoušek Thm. 2.1.1 (BU1b) | Every continuous odd map $f : S^n \to \mathbb{R}^n$ has a zero. |
| `not_exists_continuous_odd_sphere_to_ne_zero`, `not_exists_continuous_odd_sphere` | `BorsukUlam` | Matoušek Thm. 2.1.1 (BU2a) | No continuous odd map $S^n \to \mathbb{R}^n \setminus \{0\}$ or $S^n \to S^{n-1}$ exists. |
| `borsuk_ulam_innerProductSpace`, `exists_zero_of_continuous_odd_innerProductSpace`, `not_exists_continuous_odd_sphere_innerProductSpace` | `BorsukUlam` | Matoušek §2.1, Thm. 2.1.1 | Coordinate-free Borsuk–Ulam theorems for finite-dimensional real inner product spaces $E$ and normed spaces $F$ with $\operatorname{finrank}_\mathbb{R} F < \operatorname{finrank}_\mathbb{R} E$. |
| `lusternik_schnirelmann_closed`, `lusternik_schnirelmann_closed_ambient` | `LusternikSchnirelmann` | Lusternik–Schnirelmann (1934); Matoušek Thm. 2.1.1 (LS-c) | Any cover of $S^n$ by $n + 1$ closed sets has a member containing an antipodal pair $\{x, -x\}$. |
| `lusternik_schnirelmann_open`, `lusternik_schnirelmann_open_ambient` | `LusternikSchnirelmann` | Matoušek Thm. 2.1.1 (LS-o) | Any cover of $S^n$ by $n + 1$ open sets has a member containing an antipodal pair $\{x, -x\}$. |
| `ham_sandwich_measure` | `HamSandwich` | Stone–Tukey (1942); Matoušek Thm. 3.1.1 | Any $n \ge 1$ finite Borel measures on $\mathbb{R}^n$ vanishing on every affine hyperplane are simultaneously bisected by an affine hyperplane. |
| `ham_sandwich_volume` | `HamSandwich` | Matoušek §3.1 | Any $n \ge 1$ subsets of $\mathbb{R}^n$ of finite Lebesgue measure are simultaneously bisected in volume by an affine hyperplane. |
| `ham_sandwich_finset` | `HamSandwich` | Matoušek Thm. 3.1.2 | Any $n \ge 1$ finite point sets in $\mathbb{R}^n$ are simultaneously bisected by an affine hyperplane (each open half-space contains at most $\lfloor |P_i|/2 \rfloor$ points). |

## References

- K. Borsuk, *Drei Sätze über die $n$-dimensionale euklidische Sphäre*, Fundamenta Mathematicae **20** (1933), 177–190.
- L. Lusternik and L. Schnirelmann, *Méthodes topologiques dans les problèmes variationnels*, Hermann, Paris (1934).
- A. H. Stone and J. W. Tukey, *Generalized "sandwich" theorems*, Duke Math. J. **9** (1942), 356–359.
- A. W. Tucker, *Some topological properties of disk and sphere*, Proc. First Canadian Math. Congress, Montreal (1945), 285–309.
- R. M. Freund and M. J. Todd, *A constructive proof of Tucker's combinatorial lemma*, Journal of Combinatorial Theory, Series A **30** (1981), 321–325.
- J. Matoušek, *Using the Borsuk–Ulam Theorem: Lectures on Topological Methods in Combinatorics and Geometry*, Springer Universitext (2003), Chapter 2 (Sections 2.1, 2.3; Theorems 2.1.1, 2.3.1) and Chapter 3 (Section 3.1; Theorems 3.1.1, 3.1.2).
