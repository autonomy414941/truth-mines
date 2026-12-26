# Radó's covering problem for Euclidean balls

For a symmetric convex body `K ⊆ ℝ^d`, let `f(K)` denote the supremum of all `c ∈ ℝ` such that
every finite collection of translates of `K` contains a pairwise-disjoint subcollection whose union
occupies at least a fraction `c` of the volume of the total union.

## Exponential bound for balls of arbitrary radii

Write $F(K)$ for the analogous constant when the copies may also be scaled.
For every $d \ge 1$, put $R = \sqrt{27/4} \approx 2.59808$. Then

$$\frac{1}{2R^d} \le F(B^d) \le f(B^d).$$

[ExponentialBound.lean](ExponentialBound.lean) proves this directly for finite indexed families
of closed balls with arbitrary nonnegative radii (`ballCoveringRatio_reflected`). The selected
balls are pairwise disjoint, including their boundaries. The theorem
`reflected_le_radoUnitBallConstant` specializes the result to the existing unit-ball constant.
For every $b>R$, the fraction $b^{-d}$ works for all sufficiently large $d$
(`eventually_ballCoveringRatio`).

[Dall'Ara and Dumitrescu, Theorem 1.1](https://arxiv.org/pdf/2609.25288v3)
give $1/(2^d+\rho_2^d)$ for unit balls, where $\rho_2=\sqrt{5+2\sqrt 3}\approx 2.9093$.
Their arbitrary-radius bound includes an additional factor $1/((e+o(1))d\log d)$.
The theorem `two_neighbor_bound_lt_reflected` verifies that the new fraction strictly exceeds
their unit-ball formula for every $d\ge 5$. This comparison concerns those formulas.
Separate lattice estimates give stronger bounds in some small dimensions.
Section 6 of the paper reports work in preparation on three neighbors without stating a bound.

### Proof

1. **Reflect and contract.** For $p=x+u$ in a ball of radius $r$ about $x$, let
   $T_x(p)=x-u/2$. Suppose a second ball of radius $s$ about $y$ meets the first,
   and take $q=y+v$ in it. Put $a=x-y$. [ReflectedPairs.lean](ReflectedPairs.lean)
   uses the identity

   $$\|p-T_y(q)\|^2+\|q-T_x(p)\|^2+\|u-v-a/2\|^2
     =\frac94(\|a\|^2+\|u\|^2+\|v\|^2).$$

   Since $\|a\|\le r+s$, the right side is at most $R^2(r^2+s^2)$.
   Thus $q$ is within $Rr$ of $T_x(p)$ or $p$ is within $Rs$ of $T_y(q)$.

2. **Count pairs.** Partition the union measurably into cells $P_i\subseteq B_i$.
   Write $w_i=|P_i|$ and $v_i=|B_i|$. For each $p\in P_i$, the auxiliary ball
   centered at $T_{x_i}(p)$ has volume $R^d v_i$. Integrating over $P_i$ and counting
   both orientations bounds the volume of ordered pairs in cells of intersecting balls.
   For every remaining index set $S$, including the terms $i=j$, this gives

   $$\sum_{i\in S} w_i\sum_{j\in S,\ B_j\cap B_i\ne\varnothing}w_j
     \le 2R^d\sum_{i\in S}w_i v_i.$$

3. **Select greedily.** While any positive weight remains, some $i$ with $w_i>0$ has
   inner sum at most $2R^d v_i$. Keep $B_i$ and delete all balls meeting it.
   Keeping the original cell weights throughout, each deletion costs at most $2R^d$
   times the volume retained in that step. [DirectedSelection.lean](DirectedSelection.lean)
   proves the counting and selection steps for general measurable sets.

### Limit of covering by dilated neighbors

[Section 6(2) of Dall'Ara and Dumitrescu](https://arxiv.org/pdf/2609.25288v3) proposes using
$m$ neighbors of a central unit ball. Each neighbor meets the central ball, and the neighbors
have pairwise disjoint interiors. Let $\rho$ be any dilation that always covers the central
ball by the union of the $m$ neighbors dilated about their own centers.

[NeighborDilation.lean](NeighborDilation.lean) proves that for each $1\le b<(1+\sqrt3)/R$,
for all sufficiently large $n$, **every** $m\le b^n$ in dimension $n+1$ requires
$\rho\ge\sqrt7$ (`eventually_neighborDilation_ge_sqrt_seven`). In particular, even up to
$(26/25)^n$ neighbors the required dilation strictly exceeds $R$
(`eventually_neighborDilation_gt_reflected`). This obstruction concerns the proposed
universal covering step. It leaves open refinements using more information about the configuration.

Choose $bR<t<1+\sqrt3$. Unit balls centered on the sphere of radius $\sqrt3$ in
$\mathbb R^n$ cover the compact annulus $1\le\|x\|\le t$, even with open balls.
Take a finite subcover and apply the reflected bound to the corresponding closed balls.
This selects at least $(t^n-1)/(2R^n)$ disjoint balls, enough for $b^n$ neighbors
eventually. Lift their centers to height one in $\mathbb R^{n+1}$. Each lifted center
has norm two, and each is at distance $\sqrt7$ from the opposite pole $(-1,0,\ldots,0)$
of the central unit ball.

## Congruent balls in three dimensions

For congruent Euclidean unit balls `B³ ⊂ ℝ³`, the classical lower bound obtained from Blichfeldt's
principle on the densest 3D lattice packing (the face-centered cubic lattice `D₃`, scaled to minimal
vector length `4`, covolume `32 √2`) is

$$\frac{\operatorname{vol}(B^3)}{32\sqrt{2}} = \frac{\pi}{24\sqrt{2}} \approx 0.09256006.$$

(For comparison at `d = 3`, Vitali's greedy bound gives `3⁻³ = 1/27 ≈ 0.037037`, Xie–Ge's
combinatorial bound (`arXiv:2608.09744v2`, Theorem 1.4) gives `2/(3³ + 2³) = 2/35 ≈ 0.057143`, and
Dall'Ara–Dumitrescu's exponential high-dimensional bound (`arXiv:2609.25288v2`, Theorem 1.1) gives
`(2³ + ρ₂³)⁻¹ ≈ 0.030652` with `ρ₂ = √(5 + 2√3)`.)

### Three-dimensional bounds

This directory provides a complete, sorry-free, standard-axiom Lean 4 formalization settling the
open `#frontier` question `TruthMines.Results.RadoDiskCovering.RadoUnitBalls3DBeatsFCC` and establishing:

$$\frac{\pi}{24\sqrt{2}} < \frac{9661}{100000} = 0.09661 \le \frac{65267\,\pi}{1500625\sqrt{2}} \le f(B^3) \le \frac{1}{8} = 0.125.$$

Specifically:

- **Exact symbolic improvement** (`unitBallCoveringRatio_3_symbolic`, `fcc_bound_lt_symbolic`):
  $$f(B^3) \ge \frac{1566408}{1500625}\cdot\frac{\pi}{24\sqrt{2}} = \frac{65267\,\pi}{1500625\sqrt{2}} \approx 0.09661762,$$
  improving the classical Blichfeldt–FCC bound by a factor `1566408 / 1500625 > 1.04383` (more than
  `+4.38%` relative gain, closing `12.5%` of the gap between `π / (24 √2)` and the classical ceiling
  `1 / 8`).
- **Explicit rational lower bound** (`unitBallCoveringRatio_3_9661_100000`, `fcc_bound_lt_9661_100000`,
  `radoUnitBalls3DBeatsFCC_proved`): `9661 / 100000 = 0.09661` (`+4.375%` above Blichfeldt–FCC,
  closing `12.48%` of the gap to `1 / 8`).
- **General-dimension classical upper bound and corollaries** (`Defs.lean`):
  `radoUnitBallConstant d ≤ 1 / 2^d` for every `d ≥ 1` (`[NeZero d]`), together with scaling
  invariance to congruent closed balls of arbitrary positive radius `r > 0` and equivalence to
  congruent open balls in every dimension `d ≥ 1`.

### Proof of the three-dimensional bound

The proof reuses the general-dimension components from `TruthMines/Results/RadoDiskCovering/`
(`ConflictGraph.lean`, `VoronoiShell.lean`, and `LatticeCounting.lean`) and removes both rotational
and radial discretization entirely:

1. **Exact quaternion `B⁴` averaging on `SO(3)` (`QuaternionRotation.lean`)**:
   Every nonzero quaternion `q ∈ B⁴ \ {0} ⊂ ℝ⁴` induces a 3D rotation `quatRotMap q : ℝ³ → ℝ³`.
   Left and right multiplication by unit quaternions are linear isometries of `ℝ⁴` (Euler's
   four-square identity), preserving `B⁴` and 4D Lebesgue measure. By transitivity on `S²`, for any
   unit vectors `a, w ∈ S²` and any `c ∈ (-1, 1]`, the 4D volume of
   `{q ∈ B⁴ \ {0} | c ≤ ⟨a, quatRotMap q w⟩}` reduces to the north-pole slice
   `q₁² + q₂² ≤ ((1 - c) / (1 + c)) (q₀² + q₃²)` in `B⁴`. Splitting `ℝ⁴ ≃ᵐ ℝ² × ℝ²`, applying
   Fubini, and evaluating one 1D layer-cake integral with a linear integrand yields the exact
   spherical-cap fraction `(1 - c) / 2` with zero trigonometry and zero Haar-measure boilerplate.
2. **Shrunken FCC lattice `D₃(s)` (`FCCLattice.lean`)**:
   Scaled to minimal vector length `s ∈ (3, 4)` with `s² > 10` (note `s > 3` already implies
   `s² > 8`, so the second shell `s √2 > 4` is automatic, while `s² > 10` keeps
   `capPenaltyDeriv s r ≥ 0` on `(s - 3, 1]`), the FCC lattice has covolume `s³ / √2` and `12`
   kissing vectors of norm `s`. Every conflicting nearest-center lattice pair differs by one of the
   `12` kissing vectors and triggers a directed collision condition
   `‖(p - cᵢ) + R(q) (fccEquiv s u)‖ ≤ 3` at both endpoints. Splitting the directed edge cover by a
   lexicographic strict order on `ℤ³` gives two disjoint covers of all conflict edges, yielding
   `2 |V| ≤ 2 α + |E_dir|`.
3. **Exact 1D Tonelli + FTC Voronoi-shell bound (`FCCLattice.lean`)**:
   Because the 3D spherical-cap penalty `capPenalty s r = (9 - (s - r)²) / (4 s r)` on `[s - 3, 1]`
   is rational, expressing it as `∫_{s-3}^{1} capPenaltyDeriv s r · 1_{r < dist(p, cᵢ)} dr`,
   swapping integrals by Tonelli, and applying `VoronoiShell.volume_outerShell_le` reduces the total
   collision penalty to an exact rational function `6 * shellPenaltyIntegral s`. At `s = 35 / 9`,
   `6 * shellPenaltyIntegral (35 / 9) = 2773 / 68040`, giving the closed-form factor
   `(36 / 35)³ * (65267 / 68040) = 1566408 / 1500625`.

## Module Map

| File | Role |
| :--- | :--- |
| `Defs.lean` | General-`d` `UnitBallCoveringRatio`, `radoUnitBallConstant`, 3D/4D ball volumes, `f(B^d) ≤ 2⁻ᵈ`, scaling & open-ball corollaries |
| `DirectedSelection.lean` | Measure-theoretic counting and weighted disjoint selection |
| `ReflectedPairs.lean` | Euclidean identity, directed covering and product measure |
| `ExponentialBound.lean` | Arbitrary-radius and unit-ball lower bounds and comparison with Theorem 1.1 |
| `NeighborDilation.lean` | Obstruction to covering by dilates of exponentially many neighbors |
| `QuaternionRotation.lean` | Quaternion algebra on `ℝ⁴`, left/right unit-quaternion isometries, `quatRotMap`, `ℝ⁴ ≃ᵐ ℝ² × ℝ²`, and exact `volume_b4_cap_eq` |
| `FCCLattice.lean` | Shrunken FCC lattice `fccEquiv`, determinant `s³ / √2`, 12 kissing vectors, and exact 1D Voronoi-shell bound `sum_lintegral_voronoi_capPenalty_le` |
| `MainBound.lean` | Parametric 3D bound `unitBallCoveringRatio_3_of_spacing`, symbolic bound at `s = 35 / 9`, explicit `9661 / 100000`, and `rado_3d_beats_fcc` |
| `Questions.lean` | Proves `TruthMines.Results.RadoDiskCovering.RadoUnitBalls3DBeatsFCC`, registers 2 settled explicit-bound questions and 2 open follow-up questions in `#frontier` |

## Open Follow-Up Questions

- `RadoUnitBalls4DBeatsD4` (**now settled** in `TruthMines/Results/RadoLatticeCovering/Questions.lean` by
  `TruthMines.Results.RadoLatticeCovering.radoUnitBalls4DBeatsD4_proved`, establishing
  `π² / 256 < 413 / 10000 ≤ f(B⁴) ≤ 1 / 16` via the general-dimension shrunken-lattice engine).
- `RadoUnitBalls3DStrictlyBelowEighth`: Does `f(B³) < 1 / 8` hold?

## Prior-art check for the three-dimensional bound

A prior-art search was conducted on `2026-12-01` (UTC) across all 8 venues of
`tools/check_prior_art.py` (`upstream_prs_issues`, `github_issues`, `github_repositories`,
`github_code`, `palomar`, `lefttosolve`, `arxiv`, `openalex`; unedited machine report in
`experiments/rado-ball-covering/prior-work.md`), including queries for the primary survey authors
and arXiv ID (`Dall'Ara Dumitrescu`, `2604.17509`), together with direct inspection of the primary
literature (`Rado 1949 Theorem 10`, `Bereg–Dumitrescu–Jiang 2010`, `Dall'Ara–Dumitrescu
arXiv:2604.17509v3` Section 6 & Section 7.2, `Xie–Ge arXiv:2608.09744v2` Theorem 1.4, and
`Dall'Ara–Dumitrescu arXiv:2609.25288v2` Theorem 1.1):

- **Machine check**: All 8 venues returned `ok`. The matched items in `prior-work.md` are the two
  high-dimensional ball papers (`arXiv:2609.25288` by Dall'Ara–Dumitrescu and `arXiv:2608.09744` by
  Xie–Ge) plus 5 `github_code` references to `2604.17509` (cube covering `F(Q^d) < 2⁻ᵈ` in
  `1337isnot1337/solved-conjectures`, bibliography entries, and survey notes); none address
  improving `f(B³) ≥ π / (24 √2)`.
- **Literature comparison**: At `d = 3`, the classical Blichfeldt–FCC bound `π / (24 √2) ≈ 0.092560`
  strictly exceeds Vitali's greedy bound (`1 / 27 ≈ 0.037037`), Xie–Ge's combinatorial bound
  (`2 / 35 ≈ 0.057143`, `arXiv:2608.09744v2` Theorem 1.4), and Dall'Ara–Dumitrescu's exponential
  high-dimensional bound (`(8 + (5 + 2√3)^(3/2))⁻¹ ≈ 0.030652`, `arXiv:2609.25288v2` Theorem 1.1).
  No prior proof or Lean 4 formalization improving `f(B³) ≥ π / (24 √2)` was found in indexed
  public venues as of `2026-12-01` (as with any registry search, this does not rule out unpublished
  work).

## Reproduce

```sh
lake build TruthMines.Results.RadoBallCovering.NeighborDilation
python3 -B tools/verify_lean.py --compiled TruthMines/Results/RadoBallCovering/DirectedSelection.lean \
  TruthMines/Results/RadoBallCovering/ReflectedPairs.lean TruthMines/Results/RadoBallCovering/ExponentialBound.lean \
  TruthMines/Results/RadoBallCovering/NeighborDilation.lean
lake build TruthMines
python3 tools/verify_lean.py --json TruthMines/Results/RadoBallCovering/Defs.lean
python3 tools/verify_lean.py --json TruthMines/Results/RadoBallCovering/QuaternionRotation.lean
python3 tools/verify_lean.py --json TruthMines/Results/RadoBallCovering/FCCLattice.lean
python3 tools/verify_lean.py --json TruthMines/Results/RadoBallCovering/MainBound.lean
python3 tools/verify_lean.py --json TruthMines/Results/RadoBallCovering/Questions.lean
python3 tools/verify_lean.py --json --theorem TruthMines.Results.RadoBallCovering.radoUnitBalls3DBeatsFCC_proved TruthMines/Results/RadoBallCovering/Questions.lean
python3 tools/verify_lean.py --json --theorem TruthMines.Results.RadoBallCovering.radoUnitBalls3DSymbolicBound_proved TruthMines/Results/RadoBallCovering/Questions.lean
python3 tools/verify_lean.py --json --theorem TruthMines.Results.RadoBallCovering.radoUnitBalls3D9661Div100000_proved TruthMines/Results/RadoBallCovering/Questions.lean
python3 tools/verify_lean.py --json --theorem TruthMines.Results.RadoBallCovering.rado_3d_beats_fcc TruthMines/Results/RadoBallCovering/MainBound.lean
python3 tools/verify_lean.py --json --theorem TruthMines.Results.RadoBallCovering.radoUnitBallConstant_3_le_eighth TruthMines/Results/RadoBallCovering/MainBound.lean
python3 tools/verify_lean.py --json --theorem TruthMines.Results.RadoBallCovering.radoUnitBallConstant_le_inv_two_pow TruthMines/Results/RadoBallCovering/Defs.lean
python3 tools/check_records.py
python3 -m mining
printf "import TruthMines\n#frontier\n" > /tmp/frontier_check.lean && lake env lean /tmp/frontier_check.lean
```
