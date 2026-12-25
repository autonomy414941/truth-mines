# `quintic-artin-p7` — Finite-Field $\mathbb{F}_7$ Quinary Tournament Obstruction Certificate

This certificate family discharges the finite-field predicate
`TruthMines.Results.PadicQuinticArtin.QuinaryCanonicalFaceObstruction7` used in
`TruthMines/Results/PadicQuinticArtin/Solution.lean` (`padic_quintic_artin_seven_of_certificate`) to prove
Emil Artin's conjecture for homogeneous quintic forms ($d = 5$) in $N \ge 26 = 5^2 + 1$ variables
over $\mathbb{Q}_7$.

## Mathematical Role & Why Dumke (2017) Stopped at $q > 9$

Jan H. Dumke (*Math. Comp.* 86 (2017), 2469–2478) proved Artin's conjecture for quintic forms in
$N \ge 26$ variables over $\mathbb{Q}_p$ whenever the residue cardinality satisfies $q > 9$ by
showing that no nonsingular-zero-free **4-variable** tournament quintic exists over $\mathbb{F}_q$
for $q \ge 11$.

At $p = 7$, 4-variable elimination genuinely fails: exhaustive enumeration across all $4$ canonical
4-vertex tournament shapes $g_1, g_2, g_3, g_4$ and all $6^6 = 46{,}656$ non-zero edge-coefficient
tuples per shape ($186{,}624$ tuples partitioned into $318$ diagonal/automorphism orbits) uncovers
**4 surviving orbit representatives** without nonsingular $\mathbb{F}_7$-zeros:

1. Orbit `229` (shape $g_2$, `ec = (1,1,1,1,3,6)`): two non-degenerate 4-variable forms whose only
   $\mathbb{P}^3(\mathbb{F}_7)$-zeros are the $4$ coordinate vertices $e_0, e_1, e_2, e_3$.
2. Orbits `263` and `271` (shape $g_3$, `ec = (1,3,1,1,1,2)` and `(1,3,1,2,3,1)`): two cones with
   1-dimensional radical, each having $29$ projective zeros all lying on $\bigcup_{i=0}^3 \langle e_i, r \rangle$.

Because $N \ge 26$ gives $\dim_{\mathbb{F}_7} V + 6 \le N$ for the maximal zero subspace $V$ of a
minimal modulo-$7$ model (formalized in `PadicMinimization.lean`) and Warning's Second Theorem
yields $|Z(f)| \ge 7^{\dim V + 1}$, `SubspaceExtraction.lean` extracts a **5-element** projective
zero clique (without needing linear independence), pulling $f$ back to a **5-variable** tournament
quintic $G \in \mathbb{F}_7[x_0, \dots, x_4]$. In `Main.lean`, Lean 4 proves that every
4-variable coordinate-hyperplane restriction $G|_{x_r = 0}$ ($r \in \{0, \dots, 4\}$) reduces under
$S_4$ to one of the four canonical tournament shapes.

## Stages Verified by `verify.cpp`

1. **Self-tests & tournament completeness**:
   - Checks that all $2^6 = 64$ orientations of $K_4$ map under $S_4$ to shapes $g_1, \dots, g_4$
     (also proved in Lean 4 by kernel `decide` in `four_vertex_tournament_shapes`).
   - Checks ternary interior-zero cap (`t1_survivors = 12204`, `t2_survivors = 12204`,
     `max_projective_zeros = 4`).
   - Runs $500$ random 4-variable polynomial vs. bivariate-slice equivalence tests, $100$ random
     $c_{00} \to 1$ normalization tests, and $10$ planted 5-variable simplex-gluing recovery tests.
2. **Exhaustive 4-variable scan (318 orbits / 186,624 edge tuples)**:
   - Intersects the six affine bivariate slices $x_0 = 1, x_1 = u_0 \in \mathbb{F}_7^\times$ using
     a $c_{00} = 1$ normalized 36-point 1-jet bitset engine and 144-lane packed `U1024` bitsets,
     then checks full $\mathbb{P}^3(\mathbb{F}_7)$ nonsingularity on every slice survivor.
   - Collects all $4$ quaternary orbit survivors, independently cross-checks each against the
     56-monomial `Poly4` evaluator, and verifies `fifth_clique_zeros = 0`.
3. **5-variable simplex boundary gluing (`Stage 3`)**:
   - Expands the full $S_4 \ltimes (\mathbb{F}_7^\times)^4$ monomial orbit of the $4$ survivors to
     obtain all `93,312` nonsingular-zero-free 4-variable tournament quintics over $\mathbb{F}_7$
     (explicitly verifying closure under overall scalar multiplication $c \in \mathbb{F}_7^\times$,
     since $(c^5)^5 \equiv c \pmod 7$).
   - Checks all 5-tuples $(G_0, G_1, G_2, G_3, G_4) \in \mathcal{S}_4^5$ for compatibility across
     all $\binom{5}{2} = 10$ shared 3-variable coordinate faces, certifying
     `compatible_5face_gluings = 0` and `quinary_survivors = 0`.

## Running

```bash
python3 -E -B -O tools/verify_certificates.py certificates/quintic-artin-p7 --tier all
```
