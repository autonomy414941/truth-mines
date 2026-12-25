# Chvátal's Toughness Conjecture: New `13 / 8` Chordal Resistance-Curvature Threshold and Relaxation Barriers

Pure-kernel Lean 4 (`v4.35.0`, `-DwarningAsError=true`, `0 sorry`, `0 native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only) advances and relaxation infrastructure around **Chvátal's Toughness Conjecture (`wp-chvatal-s-toughness-conjecture`, Chvátal 1973)**.

## Main Literature-Advancing Results

1. **New World-Record Lower Bound `t*_{RN} ≥ 13 / 8` (and `t*_{RP} ≥ 13 / 8`) on Devriendt–Wang Resistance-Curvature Toughness Thresholds, Even on Chordal Graphs (`ChordalTwinSunResistanceRecord.lean`)**:
   - Zhiyu Wang (*Toughness Bounds for Fractional Hamiltonicity and Resistance Positivity*, `arXiv:2609.03412`, Sep 3, 2026, Theorem 4 & p. 3) proved `3 / 2 ≤ t*_{RN} ≤ t*_{RP} ≤ t*_{FH} ≤ 10` using non-chordal join-subdivision graphs `J_{2 ℓ + 4, ℓ}` of toughness `3 / 2 - 1 / (ℓ + 2)`. No lower bound strictly above `3 / 2` was previously known for `t*_{RN}` or `t*_{RP}`.
   - We introduce the `(ℓ + 6 m)`-vertex `6`-vertex twin-leaf sun-join family `twinSunJoinGraph l m := multiPortSunJoinGraph 2 2 1 l m` (`2` ports + `2` hubs forming `K₄`, plus `2` degree-`2` simplicial leaves sharing `port 1`, joined across `m` copies with a global port clique `K_{2 m}` and universal apex clique `K_ℓ` — strictly smaller than Bauer–Broersma–Veldman's `(ℓ + 7 m)`-vertex `7`-vertex gadget `G(M; ℓ, m)`).
   - We prove that `twinSunJoinGraph l m` is **chordal** (`isChordalGraph_multiPortSunJoinGraph`), has **exact closed-form toughness** `(3 m + ℓ) / (2 m + 1)` for all `ℓ ≥ 2, m ≥ 1` (`isTough_twinSunJoinGraph`, `exists_tight_separator_multiPortSunJoinGraph`), and for all `4 ℓ + 5 ≤ m` excludes **every** degree-`≤ 2` point in Edmonds' closed spanning-tree base polytope (`not_isResistanceNonnegativeWitness_twinSunJoinGraph`, via a `4`-set laminar base-polytope decomposition `A₁ + A₂ + A₃ + A₄ ≤ 1 + 1 + 4 + 5 = 11` per copy under integer vertex weights `(4, 2, 1, 0)`), and hence excludes both resistance-positive witnesses and fractional Hamiltonian cycles (`not_isFractionalHamiltonianCycle_twinSunJoinGraph`). Setting `m = 4 ℓ + 5` gives toughness `(13 ℓ + 15) / (8 ℓ + 11) → 13 / 8⁻`, improving Wang's `3 / 2` record by `+ 1 / 8` (`chordal_13_div_8_minus_eps_tough_non_RN`).
2. **Sharp `3 / 2 + 1 / (8 s_p) ≤ 13 / 8` Multi-Port Chordal Sun-Join Ceiling Theorem (`ChordalTwinSunResistanceRecord.lean`)**:
   - Across the general `(p, r, s_p)` multi-port chordal sun-join family `multiPortSunJoinGraph p r s_p l m` (`1 ≤ s_p < p`, `1 ≤ m`), whenever the `(4, 2, 1, 0)` spanning-tree forest-saving excess `(r - p - s_p + 2) / 2` is positive (`p + s_p - 1 ≤ r`) and `4 ℓ ≤ (r - p - s_p + 2) m`, an explicit `(r m + 1)`-component separator of size `ℓ + (s_p + r) m` forces `¬ IsTough (3 / 2 + 1 / (8 s_p)) (multiPortSunJoinGraph p r s_p l m)` and in particular `¬ IsTough (13 / 8) (multiPortSunJoinGraph p r s_p l m)` (`multiPortSunJoin_toughness_ceiling_obstruction`), proving `13 / 8` is the sharp asymptotic ceiling of the multi-port sun-join method (uniquely attained at `(p, r, s_p) = (2, 2, 1)`).

## Supporting Pure-Kernel Infrastructure Modules

- `ToughnessAnd2FactorBarrier.lean`: Graph toughness `ComponentPartition` / `IsTough`, Chvátal's `1`-toughness necessity theorem, Tutte's `2`-factor barrier inequality, and the exact `(4 s² + 7 s + 2) / (2 s² + 5 s + 3)`-tough no-`2`-factor family `ejksHubGraph s`.
- `LaminarCutChordalTransfer.lean`: Scheinerman–Ullman subtour-LP equivalence (`isFractionalHamiltonianCycle_iff_subtourLP`), submodular cut uncrossing (`shorePotential_uncross_drop`), Buneman's four-point inequality on laminar cut metrics (`cutMetric_four_point`), telescoping chordal supergraph proof (`isChordalGraph_unitBallSupergraph`), and laminar chordal toughness transfer (`wang_chordal_toughness_transfer`).
- `SpanningTreePolytopeAndResistance.lean`: Edmonds' spanning-tree base polytope (`IsSpanningTreeBasePoint`), resistance-positivity and resistance-nonnegativity witnesses (`IsResistancePositiveWitness`, `IsResistanceNonnegativeWitness`), `(n - 1) / n` rescaling (`fractionalHamiltonian_implies_resistancePositive`), weighted spanning-tree degree obstructions, and baseline `J_{m, ℓ}` comparison.
- `TightPartitionSubmodularEngine.lean`: Songling Shan's (`arXiv:2611.12519`, Nov 2026) supermodular directed-cut identity, `k`-tight vertex-partition lattice (`isKTight_inter_and_union`, `existsUnique_maximalKTight_containing`), and `k`-sparse edge-exchange theorem (`isKSparse_edgeExchangeGraph`).
- `Statement.lean`: Core definitions (`ComponentPartition`, `IsTough`, `EdgeWeight`, `IsFractionalHamiltonianCycle`, `IsChordalGraph`, `IsSpanningTreeBasePoint`, `IsResistanceNonnegativeWitness`, `SunJoinVertex`, `multiPortSunJoinGraph`, `twinSunJoinGraph`) and headline claims (`Claim.chordal13Over8MinusEpsToughNonRNTheorem_proved`, `Claim.multiPortSunJoin13Over8CeilingObstruction_proved`).
- `Solution.lean`: Proves `chordal13Over8MinusEpsToughNonRNTheorem_proved` and `multiPortSunJoin13Over8CeilingObstruction_proved`.


## Verification

From the repository root:

```bash
lake build TruthMines.Results.ChvatalToughnessRelaxations.Solution TruthMines.Results.ChvatalToughnessRelaxations.TightPartitionSubmodularEngine
python3 -E -B tools/verify_lean.py --compiled --require-compiled TruthMines/Results/ChvatalToughnessRelaxations/*.lean
```
