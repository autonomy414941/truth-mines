# Radó's Covering Problem for Congruent Unit Disks (`f(B²) ≥ 571 / 2500 > π / (8 √3)`)

For any finite collection `𝒞 = {B̄(c, 1) : c ∈ X}` of congruent closed unit disks in `ℝ²`, Radó's covering constant `f(B²)` (`radoUnitDiskConstant`) is the largest constant `c ≥ 0` such that `𝒞` always contains a pairwise-disjoint subcollection `𝒮 ⊆ 𝒞` satisfying

```text
volume (⋃_{D ∈ 𝒮} D) ≥ c * volume (⋃_{D ∈ 𝒞} D).
```

In 1949, Richard Rado (*Some covering theorems (I)*, Proc. London Math. Soc. 51 (1949), Theorem 10) applied Blichfeldt's principle to the hexagonal lattice of minimal spacing `4` (covolume `8 √3`) to establish

```text
f(B²) ≥ π / (8 √3) ≈ 0.22672492.
```

Improving this 77-year-old lower bound is explicitly posed as **Open Problem 2** in Gian Maria Dall'Ara and Adrian Dumitrescu, *Rado's covering problem for cubes and balls: a survey* ([`arXiv:2604.17509v3`](https://arxiv.org/abs/2604.17509), Section 7.2, November 2026), and is also cited as the planar state of the art in Chengfei Xie and Gennian Ge ([`arXiv:2608.09744v2`](https://arxiv.org/abs/2608.09744), August 2026).

This directory provides a complete, sorry-free, standard-axiom Lean 4 formalization establishing

```text
π / (8 √3) < 571 / 2500 = 0.2284 ≤ f(B²) ≤ 1 / 4,
```

strictly improving Rado's 1949 bound by more than `+0.001675` (`+0.738%`, closing about `7.2%` — more than `7.19%` — of the remaining gap to `1 / 4`), together with the formal upper bound `f(B²) ≤ 1 / 4` (`radoUnitDiskConstant_le_quarter`) and immediate scaling and open-disk corollaries (`unitDiskCoveringRatio_closedBalls_of_pos`, `unitDiskCoveringRatio_openBalls_of_pos`).

## Modules

- `TruthMines/Results/RadoDiskCovering/Defs.lean`: Core definitions (`unionClosedBalls`, `unionOpenBalls`, `UnitDiskCoveringRatio`, `radoUnitDiskConstant`), disjointness characterization (`disjoint_closedBall_one_iff`), planar disk volume (`volume_closedBall_two`, `volume_closedBall_two_one`), sharp classical upper bound (`unitDiskCoveringRatio_le_quarter`, `radoUnitDiskConstant_le_quarter` giving `f(B²) ≤ 1 / 4`), and arbitrary-radius / open-disk corollaries.
- `TruthMines/Results/RadoDiskCovering/ConflictGraph.lean`: **Standalone finite-graph edge-deletion lemma** (`exists_indep_card_add_edges_ge`): if a finite set of ordered pairs `E` covers every colliding pair in `V`, then `V` admits an independent subset `I ⊆ V` with `V.card ≤ I.card + E.card`.
- `TruthMines/Results/RadoDiskCovering/VoronoiShell.lean`: **Standalone general-dimension Voronoi homothety theorem** (`volume_unionClosedBalls_homothety` for every dimension `d`, and `volume_outerShell_le` for `d ≥ 1` (`[NeZero d]`)): for every finite center set `X ⊂ ℝ^d` and every `r ∈ [0, 1]`,
  ```text
  ENNReal.ofReal (r ^ d) * volume (unionClosedBalls X 1) ≤ volume (unionClosedBalls X r),
  ```
  proved via tie-broken Borel Voronoi cells and a three-line triangle-inequality contraction `c_i + r (p - c_i) ∈ V_i ∩ B̄(c_i, r)`.
- `TruthMines/Results/RadoDiskCovering/LatticeCounting.lean`: **Standalone general-dimension Blichfeldt sum-`lintegral` identity** (`lintegral_lattice_count_eq_volume`): for any continuous linear equivalence `L : ℝ^d ≃L[ℝ] ℝ^d` with fundamental parallelepiped `fundCell L = L '' [0, 1)^d`, any measurable set `S`, and any finite integer box `B` covering active translates,
  ```text
  ∫⁻ t in fundCell L, ∑ z ∈ B, S.indicator 1 (t + L z) = volume S.
  ```
- `TruthMines/Results/RadoDiskCovering/HexagonalLattice.lean`: Rotated hexagonal lattice `hexEquiv ℓ hℓ θ` with determinant `(√3 / 2) ℓ²`, exact quadratic-form norm `ℓ² (a² + a b + b²)`, second-shortest-vector separation (`16 < 3 ℓ²` forces every colliding pair to be one of the six shortest lattice steps `±w_k`), Borel collision sets with translation symmetry `volume (collisionSet c w) = volume (collisionSet c (-w))`, discrete-angle interval counting (`card_cos_ge_cos_le`), elementary cosine Taylor bound (`cos_alpha_le`), and telescoping `∑ √j` / summation-by-parts bounds.
- `TruthMines/Results/RadoDiskCovering/MainBound.lean`: Parametric `(M, K)` proof (`unitDiskCoveringRatio_of_param`) and instantiation at `ℓ₀ = 99 / 25`, `M = 100000`, `K = 1000000` proving `unitDiskCoveringRatio_571_2500`, `rado_1949_bound_lt_571_2500`, and `rado_unit_disks_beats_1949`.
- `TruthMines/Results/RadoDiskCovering/Questions.lean`: `@[open_question, search_keys ...]` frontier declarations:
  - Settled: `DallAraDumitrescuOpenProblem2`, `RadoUnitDisksBeats1949`, `RadoUnitDisks571Div2500`, `VoronoiShellHomothety`, and (in `TruthMines/Results/RadoBallCovering/`) `RadoUnitBalls3DBeatsFCC`.
  - Open next question: `RadoUnitDisksQuarterConjecture`.

## Proof architecture

Rado's 1949 proof takes a hexagonal lattice of spacing `ℓ > 4` so that distinct lattice points falling in `U = ⋃_{c ∈ X} B̄(c, 1)` automatically yield disjoint unit disks with zero collisions. Shrinking the spacing to `ℓ = 4 - ε` (`ε > 0`) increases the lattice density by a **first-order** factor `1 + ε / 2 + O(ε²)`, while collisions between closest-center Voronoi disks occur only when both lattice points lie in the outer shell `U \ U_{1 - ε}` of relative area `≤ 1 - (1 - ε)² = O(ε)` **and** the connecting lattice vector points inside a narrow angular cone of half-width `O(√ε)`. Averaging over rotations therefore keeps the expected collision loss at `O(ε^(3/2))`, which strictly beats the linear `Ω(ε)` density gain.

To avoid polar coordinates, Fubini's theorem, `arccos` integration, and Bochner integrability entirely, the formalization discretizes both the rotation angle (`K` equally spaced rotations `θ_m = m π / (3 K)`) and the radial profile (`M` telescoping shells `r_j = (ℓ - 3) + (j / M)(4 - ℓ)`), using pure `ENNReal` `lintegral` throughout:

1. **Voronoi assignment & shortest-step collisions**: Assign each `p ∈ U` to its tie-broken closest center `c(p) ∈ X`. For `ℓ = 99 / 25`, `3 ℓ² = 29403 / 625 > 16`, so distinct lattice points whose assigned unit disks intersect (`dist (c(p)) (c(q)) ≤ 2`, hence `dist p q ≤ 4`) must differ by one of the six shortest lattice vectors `±w_k(θ_m)`. Deleting one endpoint per colliding edge yields an independent subset `I` with `|V| ≤ |I| + |E|`, and `dist (c(p)) (c(q)) > 2` automatically implies injectivity of `p ↦ c(p)` on `I`.
2. **Blichfeldt `lintegral` identity & direction symmetry**: Integrating `|V(m, t)|` and `|E(m, t)|` over the fundamental parallelogram `fundCell (hexEquiv ℓ θ_m)` gives `volume U` and `∑_{k=0}^2 volume (collisionSet c (w_k(θ_m)))`, respectively. Translation invariance `volume (collisionSet c w) = volume (collisionSet c (-w))` turns twice the sum over all `K` rotations into the sum over all `6 K` equally spaced directions `φ_a = a π / (3 K)`.
3. **Pointwise discrete-angle bound & telescoping shells**: For `p ∈ U` at distance `r` from `c(p)`, collisions require `r ≥ ℓ - 3` and `cos (φ_a - φ₀) ≥ 1 - t(r)` where `t(r) = (9 - (ℓ - r)²) / (2 ℓ r)`. Using Mathlib's `Real.cos_bound`, `α(r) = (1004 / 1000) √(2 t(r))` satisfies `cos (α(r)) ≤ 1 - t(r)`, so at most `6 K α(r) / π + 1` of the `6 K` angles collide at `p`. Grouping points by `M` shells, applying `volume_outerShell_le`, summing by parts, and applying `∑_{j=1}^M √j ≤ (2 / 3)(M + 1) √(M + 1)` yields a closed-form upper bound whose instantiation at `ℓ = 99 / 25` (`4 - ℓ = 1 / 25`, rational square root `1 / 5`), `M = 100000`, `K = 1000000` proves `f(B²) ≥ 571 / 2500 = 0.2284`.

## Prior-art check

A prior-art search was conducted on `2026-12-01` (UTC) across arXiv, OpenAlex, GitHub issues/PRs/repositories/code (`tools/check_prior_art.py` with authenticated GitHub and OpenAlex access; full unedited machine report recorded in `experiments/rado-disk-covering/prior-work.md`), Palomar Registry, `lefttosolve2/open-math-agents`, `google-deepmind/formal-conjectures`, and active Lean proof repositories (`Balllvin/no-more-guessing`, `1337isnot1337/solved-conjectures`, `okidoki9903/unsolved-science`):

- **Primary literature status**: Dall'Ara and Dumitrescu (`arXiv:2604.17509v3`, November 2026, Section 7.2) explicitly list improving R. Rado's 1949 bound `f(B²) ≥ π / (8 √3)` as **Open Problem 2**. Xie and Ge (`arXiv:2608.09744v2`, August 2026) and Dall'Ara and Dumitrescu (`arXiv:2609.25288v2`, September 2026, Theorem 1.1) improve the high-dimensional asymptotic regime; Theorem 1.1 of `arXiv:2609.25288v2` proves `f(B^d) ≥ (2^d + ρ₂^d)^{-1}` with `ρ₂ = √(5 + 2 √3) ≈ 2.9093`, which evaluates to `(4 + 5 + 2 √3)^{-1} ≈ 0.0802 ≪ π / (8 √3)` at `d = 2`.
- **Related public formalizations (distinct problems)**: Public proofs found in the search settle different open problems from the same survey — specifically `F(Q²) ≥ 3 / 25` for non-congruent squares (`Balllvin/no-more-guessing#14`, `lefttosolve2/open-math-agents#148069`, `okidoki9903/unsolved-science#1940`) and `F(Q^d) < 2^{-d}` for `d ≥ 3` (`1337isnot1337/solved-conjectures#341`).
- **Novelty status**: **0 hits** were found for any improvement to Rado's 1949 lower bound `f(B²) ≥ π / (8 √3)` or any Lean 4 formalization thereof. As with any registry audit, zero hits cover only indexed public venues as of `2026-12-01` and do not rule out unpublished work.

## Next open questions (`#frontier`)

- `TruthMines.Results.RadoDiskCovering.RadoUnitDisksQuarterConjecture`: Does `radoUnitDiskConstant = 1 / 4`? (Implied by the Bereg–Dumitrescu–Jiang conjecture `F(B²) = 1 / 4`; the current formally proved bracket is `[571 / 2500, 1 / 4] = [0.2284, 0.25]`.)
- `TruthMines.Results.RadoDiskCovering.RadoUnitBalls3DBeatsFCC`: **Now settled** in `TruthMines/Results/RadoBallCovering/` (`radoUnitBalls3DBeatsFCC_proved`), establishing `π / (24 √2) < 9661 / 100000 ≤ 65267 π / (1500625 √2) ≤ f(B³) ≤ 1 / 8`.

## Reproduce

```sh
lake build TruthMines
python3 tools/verify_lean.py --json TruthMines/Results/RadoDiskCovering/Defs.lean
python3 tools/verify_lean.py --json TruthMines/Results/RadoDiskCovering/ConflictGraph.lean
python3 tools/verify_lean.py --json TruthMines/Results/RadoDiskCovering/VoronoiShell.lean
python3 tools/verify_lean.py --json TruthMines/Results/RadoDiskCovering/LatticeCounting.lean
python3 tools/verify_lean.py --json TruthMines/Results/RadoDiskCovering/HexagonalLattice.lean
python3 tools/verify_lean.py --json TruthMines/Results/RadoDiskCovering/MainBound.lean
python3 tools/verify_lean.py --json --theorem TruthMines.Results.RadoDiskCovering.dallAraDumitrescuOpenProblem2_proved TruthMines/Results/RadoDiskCovering/Questions.lean
python3 tools/verify_lean.py --json --theorem TruthMines.Results.RadoDiskCovering.radoUnitDisksBeats1949_proved TruthMines/Results/RadoDiskCovering/Questions.lean
python3 tools/verify_lean.py --json --theorem TruthMines.Results.RadoDiskCovering.radoUnitDisks571Div2500_proved TruthMines/Results/RadoDiskCovering/Questions.lean
printf "import TruthMines\n#frontier\n" > /tmp/frontier_check.lean && lake env lean /tmp/frontier_check.lean
```
