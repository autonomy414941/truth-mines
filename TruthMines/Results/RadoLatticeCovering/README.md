# Universal Non-Sharpness of Blichfeldt's Bound and Record `D₄` / `E₈` Bounds for Radó's Covering Problem

For congruent closed unit balls `B^d ⊂ ℝ^d`, let `f(B^d)` (`radoUnitBallConstant d`) denote the
supremum of all `c ∈ ℝ` such that every finite collection of closed unit balls in `ℝ^d` contains a
pairwise-disjoint subcollection whose union occupies at least a fraction `c` of the total union
volume.

For any full-rank lattice `L ⊂ ℝ^d` with minimal nonzero vector length `l₁ > 0` and covolume
`|\det L|`, rescaling `L` to minimal spacing `4` and averaging over translates via Blichfeldt's
principle (Radó 1949) yields the classical lattice lower bound

$$f(B^d) \ge \frac{\operatorname{vol}_d(B^d)}{|\det L| \cdot (4 / l_1)^d}.$$

In particular, the optimal lattice sphere packings `D₄` (Hurwitz lattice in `ℝ⁴`, kissing number
`24`) and `E₈` (the 8D root lattice, kissing number `240`, optimal among all 8D sphere packings by
Viazovska 2017) yield the classical lower bounds

- `d = 4` (`D₄`): `π² / 256 ≈ 0.03855314`,
- `d = 8` (`E₈`): `π⁴ / 98304 ≈ 0.00099090`.

(For comparison at `d = 4` and `d = 8`: Vitali's greedy bound gives `3⁻⁴ ≈ 0.012346` and
`3⁻⁸ ≈ 0.0001524`; Xie–Ge's combinatorial bound (`arXiv:2608.09744v2`, Theorem 1.4) gives
`2 / (3⁴ + 2⁴) ≈ 0.020619` and `2 / (3⁸ + 2⁸) ≈ 0.0002934`; and Dall'Ara–Dumitrescu's exponential
high-dimensional bound (`arXiv:2609.25288v2`, Theorem 1.1) gives
`(2⁴ + ρ₂⁴)⁻¹ ≈ 0.011410` and `(2⁸ + ρ₂⁸)⁻¹ ≈ 0.0001856` with `ρ₂ = √(5 + 2√3)`.)

## Main Results Formalized Here

This directory provides a complete, sorry-free, standard-axiom Lean 4 formalization of a unified
general-dimension shrunken-lattice covering engine (`∀ d ≥ 2`) with zero trigonometry and zero
rotational or radial discretization error, establishing:

1. **Universal Non-Sharpness of Blichfeldt's 1949 Lattice Bound (`∀ d ≥ 2, ∀ L ⊂ ℝ^d`)**
   (`exists_unitBallCoveringRatio_gt_blichfeldt`, `radoUnitBallConstant_gt_blichfeldt`,
   `radoUnitBallsUniversalBeatsBlichfeldt_proved`):
   For every dimension `d ≥ 2` and every full-rank lattice
   `L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)` with minimal nonzero vector length
   `≥ l₁ > 0`,
   $$\frac{\operatorname{vol}_d(B^d)}{|\det L| \cdot (4 / l_1)^d} < f(B^d).$$
   No Blichfeldt lattice bound is ever sharp in any dimension `d ≥ 2`.
2. **Explicit 4D `D₄` Hurwitz Lattice Record** (settling the open `#frontier` question
   `TruthMines.Results.RadoBallCovering.RadoUnitBalls4DBeatsD4`, at spacing `s = 39 / 10`):
   $$\frac{\pi^2}{256} < \frac{413}{10000} = 0.0413 \le f(B^4) \le \frac{1}{16} = 0.0625$$
   (`unitBallCoveringRatio_4_413_10000`, `d4_bound_lt_413_10000`, `rado_4d_beats_d4`,
   `radoUnitBalls4DBeatsD4_proved`), improving Blichfeldt–`D₄` by `+7.12%` (factor `1.0712×`,
   closing `11.47%` of the gap to `1 / 16` and exceeding Dall'Ara–Dumitrescu's `m = 2` bound at
   `d = 4` by `3.62×`).
3. **Explicit 8D `E₈` Root Lattice Record** (at spacing `s = 27 / 7`):
   $$\frac{\pi^4}{98304} < \frac{126}{100000} = 0.00126 \le f(B^8) \le \frac{1}{256} \approx 0.00390625$$
   (`unitBallCoveringRatio_8_126_100000`, `e8_bound_lt_126_100000`, `rado_8d_beats_e8`,
   `radoUnitBalls8DBeatsE8_proved`, `radoUnitBalls8D126Div100000_proved`), improving Blichfeldt–`E₈`
   by `+27.16%` (factor `1.2716×`, closing `9.23%` of the gap to `1 / 256` and exceeding
   Dall'Ara–Dumitrescu's `m = 2` bound at `d = 8` by `6.79×`).

## Proof Architecture

The engine reuses the general-dimension components from `TruthMines/Results/RadoDiskCovering/`
(`ConflictGraph.lean`, `VoronoiShell.lean`, `LatticeCounting.lean`) and
`TruthMines/Results/RadoBallCovering/Defs.lean`, and generalizes rotational averaging to every dimension
`d ≥ 2`:

1. **Left-invariant `O(d)` Haar averaging via Householder reflections (`OrthogonalHaar.lean`)**:
   `Orth d := Matrix.orthogonalGroup (Fin d) ℝ` is shown compact and a topological group, carrying
   a Borel probability left-Haar measure `orthHaar d`. Explicit Householder reflections prove
   transitivity of `O(d)` on the unit sphere `S^{d-1}` in every dimension. Applying Tonelli on
   `O(d) × B^d`, left-invariance of `orthHaar d`, and orthogonal invariance of `d`-dimensional
   Lebesgue measure yields the exact identity (`orthHaar_cap_mul_volume_ball_eq_cone`):
   $$\mu_{O(d)}\{g \mid c \le \langle a, g w\rangle\} \cdot \operatorname{vol}_d(B^d)
     = \operatorname{vol}_d\{q \in B^d \setminus \{0\} \mid c \|q\| \le q_0\}.$$
2. **Zero-trigonometry `B^{d+1}` cone bound and closed-form Voronoi-shell integral (`ConeVolume.lean`)**:
   Using the volume-preserving splitting `ℝ^{d+1} → ℝ × ℝ^d` (`splitFirstRestFun`), Fubini bounds
   the spherical-cone volume for `c ∈ (0, 1]` directly by elementary `rpow` integrals in `1 - c`.
   For lattice spacing `s ∈ (3, 4)` (`ε = 4 - s`, `K_s = 3 / (s (s - 3))`) and radial distance
   `r ∈ [s - 3, 1]`, the threshold satisfies `1 - c(r) ≤ K_s (r - (s - 3))`. Writing the resulting
   increasing radial majorant `coneCapBound d s r` as the 1D integral of its derivative on
   `(s - 3, 1]`, swapping with Tonelli, applying `VoronoiShell.volume_outerShell_le` and
   `1 - r^{d+1} ≤ (d + 1)(1 - r)` yields the closed-form penalty `closedShellPenalty d s` of order
   `O(ε^{(d + 2) / 2})` (`sum_lintegral_voronoi_coneCap_le`).
3. **General-`d` shrunken-lattice engine and universal Blichfeldt beat (`GeneralBound.lean`)**:
   Lexicographic edge splitting on `ℤ^m` gives `2 vol(U₁) ≤ 2 α |det L| + ∑_{u ∈ K} vol(badSet u)`
   for every orientation `g ∈ O(m)`. Averaging over `O(d + 1)` gives the parametric theorem
   `unitBallCoveringRatio_of_shrunkenLattice`. For any lattice `L` in `ℝ^d` (`d ≥ 2`), the kissing
   shell `K` is finite and strictly separated from the second shell (`l₂ > l₁`). Shrinking the
   spacing to `s = 4 - ε` increases the density factor by `(4 / s)^d ≥ 1 + d ε / 4` (Bernoulli)
   while the collision penalty is `O(ε^{(d + 1) / 2}) ⊆ O(ε^{3 / 2})` since `d ≥ 2`, strictly
   beating `1` for an explicit `ε > 0`.
4. **Structural `D₄` and `E₈` instantiations (`D4AndE8.lean`)**:
   Both lattices are represented by lower-triangular integer basis matrices (determinants `s⁴ / 2`
   and `s⁸ / 16` via `Matrix.det_of_isLowerTriangular`). A single generic helper
   `twoSupportRoots m v` constructs and counts all `C(m, 2) · 4` two-support vectors (`24` for
   `D₄`, `112` even roots for `E₈`), while `e8OddRoots` constructs the `2⁷ = 128` odd-parity roots
   of `2 E₈` via an explicit bijection from `Fin 7 → Bool`. Instantiating at `s = 39 / 10` (`D₄`)
   and `s = 27 / 7` (`E₈`) with explicit rational square-root bounds and `Real.pi_gt_d4` yields
   `413 / 10000` and `126 / 100000`.

## Module Map

| File | Role |
| :--- | :--- |
| `OrthogonalHaar.lean` | Compactness, topological group structure, `orthHaar d`, Householder transitivity on `S^{d-1}`, and exact `orthHaar_cap_mul_volume_ball_eq_cone` |
| `ConeVolume.lean` | Volume-preserving `ℝ^{d+1} → ℝ × ℝ^d` splitting, `volume_ball_cone_le`, `orthHaar_collision_le`, `closedShellPenalty`, and `sum_lintegral_voronoi_coneCap_le` |
| `GeneralBound.lean` | General-`d` lexicographic edge splitting, `unitBallCoveringRatio_of_shrunkenLattice`, and universal non-sharpness `radoUnitBallConstant_gt_blichfeldt` |
| `D4AndE8.lean` | Exact `B⁷` / `B⁸` volumes, lower-triangular `D₄` (`24` kissing) and `E₈` (`240` kissing) lattices, and explicit records `413 / 10000` (`4D`) and `126 / 100000` (`8D`) |
| `Questions.lean` | Settles `TruthMines.Results.RadoBallCovering.RadoUnitBalls4DBeatsD4`, registers 4 newly settled theorems, and adds 2 open follow-up questions to `#frontier` |

## Open Follow-Up Questions

- `RadoUnitBalls24DTripleLeech`: Formalizing the Leech lattice `Λ₂₄` (covolume `1`, minimal length
  `2`, kissing number `196560`) and plugging it into `unitBallCoveringRatio_of_shrunkenLattice` at
  `s ≈ 3.804` predicts a `≈ 3.11×` improvement over the classical Blichfeldt–Leech bound
  `π¹² / (12! · 2²⁴) ≈ 1.1501 × 10⁻¹⁰`. Can one formalize `Λ₂₄` and prove
  `UnitBallCoveringRatio 24 (3 * (π¹² / (12! · 2²⁴)))`?
- `RadoUnitBalls4DStrictlyBelowSixteenth`: Does `f(B⁴) < 1 / 16` hold?

## Prior-art check

A prior-art search was conducted on `2026-12-01` (UTC) across all 8 venues of
`tools/check_prior_art.py` (`upstream_prs_issues`, `github_issues`, `github_repositories`,
`github_code`, `palomar`, `lefttosolve`, `arxiv`, `openalex`; unedited machine report in
`experiments/rado-lattice-covering/prior-work.md`), together with direct inspection of the primary
literature (`Radó 1949`, `Bereg–Dumitrescu–Jiang 2010`, `Dall'Ara–Dumitrescu arXiv:2604.17509v3`,
`Xie–Ge arXiv:2608.09744v2`, and `Dall'Ara–Dumitrescu arXiv:2609.25288v2`):

- **Machine check**: All 8 venues returned `ok` with overall status `none_found` (`0` hits across
  all 4 queries).
- **Literature comparison**: At `d = 4` and `d = 8`, the classical Blichfeldt lattice bounds
  (`π² / 256 ≈ 0.038553` and `π⁴ / 98304 ≈ 0.0009909`) exceed all non-lattice combinatorial bounds
  (Vitali, Xie–Ge `arXiv:2608.09744v2`, and Dall'Ara–Dumitrescu `arXiv:2609.25288v2`), and no prior
  proof or Lean 4 formalization establishing universal strict non-sharpness of Blichfeldt's bound
  for all lattices in every dimension `d ≥ 2`, or explicit shrunken-lattice records for `D₄` and
  `E₈`, was found in indexed public venues as of `2026-12-01` (as with any registry search, this
  does not rule out unpublished work).

## Reproduce

```sh
lake build TruthMines
python3 tools/verify_lean.py --json TruthMines/Results/RadoLatticeCovering/OrthogonalHaar.lean
python3 tools/verify_lean.py --json TruthMines/Results/RadoLatticeCovering/ConeVolume.lean
python3 tools/verify_lean.py --json TruthMines/Results/RadoLatticeCovering/GeneralBound.lean
python3 tools/verify_lean.py --json TruthMines/Results/RadoLatticeCovering/D4AndE8.lean
python3 tools/verify_lean.py --json TruthMines/Results/RadoLatticeCovering/Questions.lean
python3 tools/verify_lean.py --json --theorem TruthMines.Results.RadoLatticeCovering.radoUnitBalls4DBeatsD4_proved TruthMines/Results/RadoLatticeCovering/Questions.lean
python3 tools/verify_lean.py --json --theorem TruthMines.Results.RadoLatticeCovering.radoUnitBallsUniversalBeatsBlichfeldt_proved TruthMines/Results/RadoLatticeCovering/Questions.lean
python3 tools/verify_lean.py --json --theorem TruthMines.Results.RadoLatticeCovering.radoUnitBalls4D413Div10000_proved TruthMines/Results/RadoLatticeCovering/Questions.lean
python3 tools/verify_lean.py --json --theorem TruthMines.Results.RadoLatticeCovering.radoUnitBalls8DBeatsE8_proved TruthMines/Results/RadoLatticeCovering/Questions.lean
python3 tools/verify_lean.py --json --theorem TruthMines.Results.RadoLatticeCovering.radoUnitBalls8D126Div100000_proved TruthMines/Results/RadoLatticeCovering/Questions.lean
python3 tools/verify_lean.py --json --theorem TruthMines.Results.RadoLatticeCovering.radoUnitBallConstant_gt_blichfeldt TruthMines/Results/RadoLatticeCovering/GeneralBound.lean
python3 tools/verify_lean.py --json --theorem TruthMines.Results.RadoLatticeCovering.rado_4d_beats_d4 TruthMines/Results/RadoLatticeCovering/D4AndE8.lean
python3 tools/verify_lean.py --json --theorem TruthMines.Results.RadoLatticeCovering.rado_8d_beats_e8 TruthMines/Results/RadoLatticeCovering/D4AndE8.lean
python3 tools/check_records.py
python3 -m mining
printf "import TruthMines\n#frontier\n" > /tmp/frontier_check.lean && lake env lean /tmp/frontier_check.lean
```
